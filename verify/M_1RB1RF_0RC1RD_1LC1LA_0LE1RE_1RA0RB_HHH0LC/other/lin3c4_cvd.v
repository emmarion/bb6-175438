From BusyCoq Require BB62.
From L3 Require lin3c3_cvd2 lin3e0_fastphi lin3e1b_fastphi2 lin3s13_vfresh lin3s9_fresh.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s5_vdesc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition freshVT (q p : nat) (tk : N) : N :=
  let j := N.of_nat (q - p) in
  let j1 := N.of_nat (q - 1 - p) in
  let lp := LpN p in
  (tk - 8 + N.of_nat (lin3s13_vfresh.cQV [2%nat] (blkN p (lp - (1 + j)))) -
   N.of_nat (lin3s13_vfresh.cQV [0%nat] (blkN p (lp - (3 + j))))
   + N.of_nat (lin3s13_vfresh.vcl (blkN p (lp - (2 + j1)))))%N.
Lemma freshVT_eq q p tk : tk = (6 * lin3e0_fastphi.LpF q + 2)%N -> freshVT q p tk = lin3s13_vfresh.freshVB q p.
Proof.
  intros ->. unfold freshVT, lin3s13_vfresh.freshVB.
  pose proof (lin3c3_cvd2.LpF_pos q) as HL.
  replace (6 * lin3e0_fastphi.LpF q + 2 - 8)%N with (3 * (2 * lin3e0_fastphi.LpF q - 2))%N by lia. reflexivity.
Qed.
Fixpoint vfreshL (fuel q : nat) (L tk G0 A : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, (2 * L - 2)%N, 2%N, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match lin3s9_fresh.findp 64 1 q with
      | Some p =>
        let b := freshVT q p tk in
        if (A + b <=? G0)%N then
          vfreshL f (q - 1) (N.div2 (N.div2 L)) (N.div2 (N.div2 tk)) G0 (A + b)%N (2%N :: tk :: acc)
        else (q, (2 * L - 2)%N, 2%N, A, acc)
      | None => lin3s13_vfresh.vdescA (S f) q (2 * L - 2)%N 2%N G0 A acc
      end
    else (q, (2 * L - 2)%N, 2%N, A, acc)
  end.
Lemma vfreshL_eq fuel : forall q L tk G0 A acc, L = lin3e0_fastphi.LpF q -> tk = (6 * L + 2)%N ->
  vfreshL fuel q L tk G0 A acc = lin3s13_vfresh.vdescA fuel q (2 * L - 2)%N 2%N G0 A acc.
Proof.
  induction fuel as [|f IH]; intros q L tk G0 A acc HL Htk; [reflexivity|].
  cbn [vfreshL]. destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Hp.
  2: { destruct (Nat.leb 2 q) eqn:Eq; [reflexivity|]. cbn [lin3s13_vfresh.vdescA]. rewrite Eq. reflexivity. }
  cbn [lin3s13_vfresh.vdescA]. unfold lin3s13_vfresh.vflevelBF.
  destruct (Nat.leb_spec 2 q) as [Hq|]; [|reflexivity].
  subst L. rewrite N.eqb_refl. cbn [andb]. rewrite Hp.
  rewrite (freshVT_eq q p tk Htk).
  destruct (N.leb (A + lin3s13_vfresh.freshVB q p) G0); [|reflexivity].
  destruct q as [|q']; [lia|]. replace (S q' - 1) with q' by lia.
  pose proof (lin3c3_cvd2.LpF_pos (S q')) as HP.
  replace (6 + 3 * (2 * lin3e0_fastphi.LpF (S q') - 2) + 2)%N with tk by lia.
  rewrite lin3c3_cvd2.LpF_S in Htk |- *.
  set (x := lin3e0_fastphi.LpF q') in *.
  assert (EL : N.div2 (N.div2 (4 * x + 1)) = x).
  { destruct x; reflexivity. }
  rewrite EL. apply IH; [reflexivity|].
  subst tk. replace (6 * (4 * x + 1) + 2)%N with (N.double (N.double (6 * x + 2))) by (rewrite !N.double_spec; lia).
  rewrite !N.div2_double. reflexivity.
Qed.
Definition vdescT (fuel q : nat) (s n G0 A : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match lin3s13_vfresh.vflevelBF q s with
      | Some b => if (A + b <=? G0)%N then
                    let L := lin3e0_fastphi.LpF (q - 1) in
                    vfreshL f (q - 1) L (6 * L + 2)%N G0 (A + b)%N (2%N :: (6 + 3 * s + n)%N :: acc)
                  else (q, s, n, A, acc)
      | None => (q, s, n, A, acc)
      end
    else (q, s, n, A, acc)
  end.
Lemma vdescT_eq fuel q s n G0 A acc : vdescT fuel q s n G0 A acc = lin3s13_vfresh.vdescA fuel q s n G0 A acc.
Proof.
  destruct fuel as [|f]; [reflexivity|]. cbn [vdescT lin3s13_vfresh.vdescA].
  destruct (Nat.leb 2 q); [|reflexivity].
  destruct (lin3s13_vfresh.vflevelBF q s) as [b|]; [|reflexivity].
  destruct (N.leb (A + b) G0); [|reflexivity].
  cbv zeta. apply vfreshL_eq; reflexivity.
Qed.
Definition vdesc_outT (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FVO q, s) =>
    if (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
        tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool then
      match vdescT q q s n G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (XVF q' s') (TVF q' s')
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma vdesc_outT_eq n L0 Dg T G Rt : vdesc_outT n L0 Dg T G Rt = vdesc_out n L0 Dg T G Rt.
Proof.
  unfold vdesc_outT, vdesc_out. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity].
  rewrite vdescT_eq.
  pose proof (lin3s13_vfresh.vdescA_eq q q s n G 0%N [] ltac:(lia)) as E.
  destruct (lin3s13_vfresh.vdescA q q s n G 0%N []) as [[[[q' s'] n'] A'] acc'].
  rewrite N.sub_0_r in E. rewrite E. reflexivity.
Qed.
