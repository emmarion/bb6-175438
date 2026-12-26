From BusyCoq Require BB62.
From L3 Require lin3c3_cvd2 lin3e0_fastphi lin3e47_fast lin3s13_vfresh lin3s9_fresh.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3s3_ret lin3c4_cvd.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition smA (q p : nat) : N :=
  N.of_nat (lin3s13_vfresh.cQV [2%nat] (blkN p (LpN p - (1 + N.of_nat (q - p)))))
  + N.of_nat (lin3s13_vfresh.vcl (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))).
Definition smB (q p : nat) : N := N.of_nat (lin3s13_vfresh.cQV [0%nat] (blkN p (LpN p - (3 + N.of_nat (q - p))))).
Lemma freshVT_split q p tk : smB q p + 8 <= tk -> freshVT q p tk + (smB q p + 8) = tk + smA q p.
Proof. unfold freshVT, smA, smB. cbv zeta. lia. Qed.
Fixpoint findpN (fuel p : nat) (qN : N) : option nat :=
  match fuel with
  | O => None
  | S f => let pN := N.of_nat p in if pN <? qN then if 3 + (qN - pN) <=? LpN p then Some p else findpN f (S p) qN else None
  end.
Lemma findpN_eq f : forall p q, findpN f p (N.of_nat q) = lin3s9_fresh.findp f p q.
Proof.
  induction f as [|f IH]; intros p q; [reflexivity|]. cbn [findpN lin3s9_fresh.findp]. cbv zeta. rewrite IH.
  destruct (N.ltb_spec (N.of_nat p) (N.of_nat q)); destruct (Nat.ltb_spec p q); try lia; [|reflexivity].
  replace (N.of_nat (3 + (q - p))) with (3 + (N.of_nat q - N.of_nat p)) by lia. reflexivity.
Qed.
Definition smAN (qN : N) (p : nat) : N :=
  let j := qN - N.of_nat p in
  N.of_nat (lin3s13_vfresh.cQV [2%nat] (blkN p (LpN p - (1 + j))))
  + N.of_nat (lin3s13_vfresh.vcl (blkN p (LpN p - (2 + (qN - 1 - N.of_nat p))))).
Definition smBN (qN : N) (p : nat) : N := N.of_nat (lin3s13_vfresh.cQV [0%nat] (blkN p (LpN p - (3 + (qN - N.of_nat p))))).
Lemma smAN_eq q p : smAN (N.of_nat q) p = smA q p.
Proof. unfold smAN, smA. cbv zeta. replace (N.of_nat (q - p)) with (N.of_nat q - N.of_nat p) by lia. replace (N.of_nat (q - 1 - p)) with (N.of_nat q - 1 - N.of_nat p) by lia. reflexivity. Qed.
Lemma smBN_eq q p : smBN (N.of_nat q) p = smB q p.
Proof. unfold smBN, smB. replace (N.of_nat (q - p)) with (N.of_nat q - N.of_nat p) by lia. reflexivity. Qed.
Fixpoint vall (q : nat) (L tk P M : N) (acc : list N) : option (N * N * N * list N) :=
  match q with
  | S (S _ as q1) =>
    match lin3s9_fresh.findp 64 1 q with
    | Some p => let m := smB q p + 8 in
      if m <=? tk then vall q1 (N.div2 (N.div2 L)) (N.div2 (N.div2 tk)) (P + smA q p) (M + m) (2 :: tk :: acc) else None
    | None => None
    end
  | _ => Some (L, P, M, acc)
  end.
Lemma vall_S q L tk P M acc : (1 <= q)%nat -> vall (S q) L tk P M acc =
  match lin3s9_fresh.findp 64 1 (S q) with
  | Some p => if smB (S q) p + 8 <=? tk then vall q (N.div2 (N.div2 L)) (N.div2 (N.div2 tk)) (P + smA (S q) p) (M + (smB (S q) p + 8)) (2 :: tk :: acc) else None
  | None => None
  end.
Proof. destruct q as [|q]; [lia|]. intros _. reflexivity. Qed.
Fixpoint vallN (q : nat) (qN L tk P M : N) (acc : list N) : option (N * N * N * list N) :=
  match q with
  | S (S _ as q1) =>
    match findpN 64 1 qN with
    | Some p => let m := smBN qN p + 8 in
      if m <=? tk then vallN q1 (N.pred qN) (N.div2 (N.div2 L)) (N.div2 (N.div2 tk)) (P + smAN qN p) (M + m) (2 :: tk :: acc) else None
    | None => None
    end
  | _ => Some (L, P, M, acc)
  end.
Lemma vallN_eq q : forall L tk P M acc, vallN q (N.of_nat q) L tk P M acc = vall q L tk P M acc.
Proof.
  induction q as [|q IH]; intros L tk P M acc; [reflexivity|]. destruct q as [|q]; [reflexivity|].
  rewrite vall_S by lia. change (vallN (S (S q)) ?qN L tk P M acc) with
    (match findpN 64 1 qN with
     | Some p => let m := smBN qN p + 8 in
       if m <=? tk then vallN (S q) (N.pred qN) (N.div2 (N.div2 L)) (N.div2 (N.div2 tk)) (P + smAN qN p) (M + m) (2 :: tk :: acc) else None
     | None => None end).
  cbv zeta. rewrite findpN_eq. destruct (lin3s9_fresh.findp 64 1 (S (S q))) as [p|]; [|reflexivity].
  rewrite smAN_eq, smBN_eq. replace (N.pred (N.of_nat (S (S q)))) with (N.of_nat (S q)) by lia. rewrite IH. reflexivity.
Qed.
Fixpoint sumTk (q : nat) (tk : N) : N := match q with S (S _ as q1) => tk + sumTk q1 (N.div2 (N.div2 tk)) | _ => 0 end.
Lemma sumTk_S q tk : (1 <= q)%nat -> sumTk (S q) tk = tk + sumTk q (N.div2 (N.div2 tk)).
Proof. destruct q as [|q]; [lia|]. intros _. reflexivity. Qed.
Lemma vall_spec q : forall L tk P M acc L' P' M' acc', (1 <= q)%nat -> vall q L tk P M acc = Some (L', P', M', acc') ->
  exists B, B + M' + P = sumTk q tk + P' + M /\
  forall fuel G0 A, (q <= fuel)%nat -> A + B <= G0 -> vfreshL fuel q L tk G0 A acc = (1%nat, 2 * L' - 2, 2, A + B, acc').
Proof.
  induction q as [|q IH]; intros L tk P M acc L' P' M' acc' Hq H; [lia|].
  destruct q as [|q].
  - cbn [vall] in H. injection H as <- <- <- <-. exists 0. split; [cbn [sumTk]; lia|].
    intros fuel G0 A Hf HB. destruct fuel as [|f]; [lia|]. cbn [vfreshL Nat.leb]. rewrite N.add_0_r. reflexivity.
  - rewrite vall_S in H by lia. remember (S q) as q1 eqn:Eq1. destruct (lin3s9_fresh.findp 64 1 (S q1)) as [p|] eqn:Ep; [|discriminate].
    destruct (N.leb_spec (smB (S q1) p + 8) tk) as [Hm|]; [|discriminate].
    apply IH in H as (B & HB & HF); [|lia]. pose proof (freshVT_split (S q1) p tk Hm) as Hs.
    exists (freshVT (S q1) p tk + B). split.
    + rewrite sumTk_S by lia. lia.
    + intros fuel G0 A Hf Hle. destruct fuel as [|f]; [lia|]. cbn [vfreshL].
      replace (Nat.leb 2 (S q1)) with true by (symmetry; apply Nat.leb_le; lia). rewrite Ep. cbv zeta.
      replace (A + freshVT (S q1) p tk <=? G0) with true by (symmetry; apply N.leb_le; lia).
      replace (S q1 - 1)%nat with q1 by lia. rewrite HF by lia. f_equal. f_equal. lia.
Qed.
Lemma tk_step x : N.div2 (N.div2 (6 * (4 * x + 1) + 2)) = 6 * x + 2.
Proof. replace (6 * (4 * x + 1) + 2) with (N.double (N.double (6 * x + 2))) by (rewrite !N.double_spec; lia). rewrite !N.div2_double. reflexivity. Qed.
Lemma sumTk_geo q : (1 <= q)%nat -> 3 * sumTk q (6 * lin3e0_fastphi.LpF q + 2) + 128 = 4 * (6 * lin3e0_fastphi.LpF q + 2).
Proof.
  induction q as [|q IH]; intro H; [lia|]. destruct q as [|q]; [reflexivity|].
  specialize (IH ltac:(lia)). rewrite (lin3c3_cvd2.LpF_S (S q)). change (sumTk (S (S q)) ?t) with (t + sumTk (S q) (N.div2 (N.div2 t))).
  rewrite tk_step. lia.
Qed.
Definition geo (tk : N) : N := (4 * tk - 128) / 3.
Lemma geo_eq q : (1 <= q)%nat -> geo (6 * lin3e0_fastphi.LpF q + 2) = sumTk q (6 * lin3e0_fastphi.LpF q + 2).
Proof. intro H. pose proof (sumTk_geo q H) as E. unfold geo.
  set (S0 := sumTk q _) in *. set (t := 6 * _ + 2) in *. clearbody S0 t. replace (4 * t - 128) with (S0 * 3) by lia. apply N.div_mul. discriminate. Qed.
Definition vfreshG (fuel q : nat) (L tk G0 A : N) (acc : list N) : nat * N * N * N * list N :=
  match q with
  | O => vfreshL fuel q L tk G0 A acc
  | _ => match vallN q (N.of_nat q) L tk 0 0 acc with
         | Some (L', P, M, acc') =>
           let E := A + (geo tk + P - M) in
           if (Nat.leb q fuel && (M <=? geo tk + P) && (E <=? G0))%bool then (1%nat, 2 * L' - 2, 2, E, acc') else vfreshL fuel q L tk G0 A acc
         | None => vfreshL fuel q L tk G0 A acc
         end
  end.
Lemma vfreshG_eq fuel q G0 A acc : let L := lin3e0_fastphi.LpF q in
  vfreshG fuel q L (6 * L + 2) G0 A acc = vfreshL fuel q L (6 * L + 2) G0 A acc.
Proof.
  cbv zeta. unfold vfreshG. rewrite vallN_eq. destruct q as [|q]; [reflexivity|].
  destruct (vall _ _ _ _ _ _) as [[[[L' P] M] acc']|] eqn:Ev; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool eqn:Eb; [|reflexivity]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [E1 E2].
  apply Nat.leb_le in E1. apply N.leb_le in E2, E3.
  assert (H1 : (1 <= S q)%nat) by lia. destruct (vall_spec _ _ _ _ _ _ _ _ _ _ H1 Ev) as (B & HB & HF).
  rewrite geo_eq in * by lia. set (S0 := sumTk (S q) _) in *. clearbody S0.
  assert (EB : S0 + P - M = B) by (clear - HB; lia). rewrite EB in *.
  symmetry. apply HF; assumption.
Qed.
Definition vdescF (fuel q : nat) (s n G0 A : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match lin3s13_vfresh.vflevelBF q s with
      | Some b => if (A + b <=? G0)%N then
                    let L := lin3e0_fastphi.LpF (q - 1) in
                    vfreshG f (q - 1) L (6 * L + 2)%N G0 (A + b)%N (2%N :: (6 + 3 * s + n)%N :: acc)
                  else (q, s, n, A, acc)
      | None => (q, s, n, A, acc)
      end
    else (q, s, n, A, acc)
  end.
Theorem vdescF_eq fuel q s n G0 A acc : vdescF fuel q s n G0 A acc = vdescT fuel q s n G0 A acc.
Proof.
  destruct fuel as [|f]; [reflexivity|]. cbn [vdescF vdescT]. destruct (Nat.leb 2 q); [|reflexivity].
  destruct (lin3s13_vfresh.vflevelBF q s) as [b|]; [|reflexivity]. destruct (A + b <=? G0); [|reflexivity].
  cbv zeta. apply vfreshG_eq.
Qed.
From L3 Require Import lin3s10_lm lin3s14_ltape lin3s13_fdacc lin3s14_fdesc lin3s14_ffast.
Fixpoint toksF (t : N) (m : nat) (X : list run) : list run :=
  match m with O => X | S m' => (S0, 1) :: (S1, 2) :: (S0, 1) :: (S1, t) :: toksF (N.double (N.double t)) m' X end.
Lemma tok_dbl a : N.double (N.double (tok a)) = tok (S a).
Proof.
  unfold tok. rewrite !N.shiftl_1_l. replace (N.of_nat (2 * S a + 3)) with (N.succ (N.succ (N.of_nat (2 * a + 3)))) by lia.
  rewrite !N.pow_succ_r', !N.double_spec. lia.
Qed.
Lemma toksF_eq m : forall a X, toksF (tok a) m X = stackN (toksN a m) ++ X.
Proof. induction m as [|m IH]; intros a X; [reflexivity|]. cbn [toksF toksN stackN app]. rewrite tok_dbl, IH. reflexivity. Qed.
Fixpoint matF (ZL : list litem) : list run :=
  match ZL with [] => [] | LRuns l :: Z' => l ++ matF Z' | LTok a m :: Z' => toksF (tok a) m (matF Z') end.
Lemma matF_eq ZL : matF ZL = matL ZL.
Proof. induction ZL as [|[l|a m] Z IH]; [reflexivity| |]; cbn [matF matL]; rewrite ?toksF_eq, IH; reflexivity. Qed.
Definition fd13F (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_fdescB_v v c with
  | Some r => Some r
  | None => match lin3e47_fast.try_fdescFW v c with
            | Some (c1, ZL) => Some (appL c1 (matF ZL), 0)
            | None => try_fdesc12_vA v c
            end
  end.
Theorem fd13F_eq v c : fd13F v c = try_fdesc13_vA v c.
Proof.
  unfold fd13F, try_fdesc13_vA. destruct (try_fdescB_v v c); [reflexivity|].
  rewrite lin3e47_fast.try_fdescFW_eq. destruct (try_fdescF v c) as [[c1 ZL]|] eqn:E; [|reflexivity].
  rewrite try_fdescF_eq in E. apply try_fdescS_spec in E. rewrite matF_eq, E. reflexivity.
Qed.
