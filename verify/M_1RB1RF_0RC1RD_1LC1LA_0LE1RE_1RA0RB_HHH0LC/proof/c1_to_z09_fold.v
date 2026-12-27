(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c1_to_z09_cross c3_to_d28_climb c6_to_m1_ucert
 d0_to_e12_ret d27_to_e65_tail d40_to_r20_jumpc e12_to_e17_bval e16_to_e16_chk e17_to_e19_step e17_to_f74_low e3_to_e25_win5 e4_to_scout1_wlift
 r13_to_r13_tlaw r13_to_s11_train r17_to_r17_abs r3_junc_to_macro s5_to_s6_dd s9_to_s10_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c1_cchild.
Import lin3s7_child.
Lemma divmod4_shift T e : ((T / 2 ^ e) mod 4 = N.land (N.shiftr T e) 3)%N.
Proof.
  rewrite N.shiftr_div_pow2. change 3%N with (N.ones 2). rewrite N.land_ones. reflexivity.
Qed.
Fixpoint borrowC2 (T e : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := N.land (N.shiftr T e) 3 in
           if (d =? 0)%N then option_map S (borrowC2 T (e + 2) f) else if (d =? 2)%N then Some O else None
  end.
Lemma borrowC2_eq fuel : forall T e, borrowC2 T e fuel = borrowC T (2 ^ e) fuel.
Proof.
  induction fuel as [|f IH]; intros T e; [reflexivity|]. cbn [borrowC2 borrowC].
  rewrite divmod4_shift. replace (4 * 2 ^ e)%N with (2 ^ (e + 2))%N
    by (rewrite N.pow_add_r; change (2 ^ 2)%N with 4%N; lia).
  rewrite IH. reflexivity.
Qed.
Definition patOK3 (T e : N) : bool :=
  let t := N.land (N.shiftr T e) 3 in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match borrowC2 T (e + 2) 64 with Some _ => true | None => false end
  else false.
Lemma patOK3_eq T e : patOK3 T e = patOK T (2 ^ e).
Proof.
  unfold patOK3, patOK. rewrite divmod4_shift.
  replace (4 * 2 ^ e)%N with (2 ^ (e + 2))%N by (rewrite N.pow_add_r; change (2 ^ 2)%N with 4%N; lia).
  rewrite borrowC2_eq. reflexivity.
Qed.
Lemma isP4_pow G Lj : isP4 G = Some Lj -> (3 * Lj + 1 = 2 ^ N.log2 (3 * Lj + 1))%N.
Proof.
  unfold isP4. intro H.
  destruct ((G =? 6 * (G / 6))%N && N.even (N.log2 (3 * (G / 6) + 1)) && (4 <=? N.log2 (3 * (G / 6) + 1))%N &&
            (3 * (G / 6) + 1 =? 2 ^ N.log2 (3 * (G / 6) + 1))%N)%bool eqn:E; [|discriminate].
  injection H as <-. apply andb_prop in E as [_ E]. apply N.eqb_eq in E. exact E.
Qed.
End lin3c1_cchild.

Module lin3c3_cvd2.
Lemma LpF_S p : lin3e0_fastphi.LpF (S p) = (4 * lin3e0_fastphi.LpF p + 1)%N.
Proof. rewrite !lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma LpF_pos p : (1 <= lin3e0_fastphi.LpF p)%N.
Proof. unfold lin3e0_fastphi.LpF. lia. Qed.
End lin3c3_cvd2.

Module lin3c4_cdiv.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
Local Open Scope N_scope.
Definition rd (T e : N) : N := N.land (N.shiftr T e) 3.
Lemma rd_eq T e : rd T e = (T / 2 ^ e) mod 4.
Proof. symmetry. apply lin3c1_cchild.divmod4_shift. Qed.
Lemma rd4_eq T k : rd T (2 * k) = (T / 4 ^ k) mod 4.
Proof. rewrite rd_eq, N.pow_mul_r. reflexivity. Qed.
Lemma pow_e2 e : 4 * 2 ^ e = 2 ^ (e + 2).
Proof. rewrite N.pow_add_r. change (2 ^ 2) with 4. lia. Qed.
Fixpoint lowWD (T : N) (h : nat) : list ps :=
  match h with O => [] | S h' => pairOf (rd T (2 * N.of_nat (S h'))) :: lowWD T h' end.
Lemma lowWD_eq T h : lowWD T h = lowW T h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowWD lowW]. rewrite rd4_eq, IH. reflexivity. Qed.
Definition critbHD (P : nat) (T D : N) (h : nat) : bool :=
  if Nat.leb P h then okb (lowWD T P)
  else ((D + 7 <=? 4 ^ N.of_nat h) && negb (rd T (2 * N.of_nat h) =? 3) && okb (lowWD T h))%bool.
Lemma critbHD_eq P T D h : critbHD P T D h = critbH P T D h.
Proof. unfold critbHD, critbH. rewrite rd4_eq, !lowWD_eq. reflexivity. Qed.
Definition critbD (P : nat) (T D : N) : bool := critbHD P T D (N.to_nat (N.log2 (D + 7) / 2 + 1)).
Lemma critbD_eq P T D : critbD P T D = critb P T D.
Proof. unfold critbD. rewrite critbHD_eq. reflexivity. Qed.
Definition critb8D (P : nat) (T D : N) : bool :=
  let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  (critbHD P T D h || critbHD P T D (S h) || critbHD P T D (S (S h)) || critbHD P T D (S (S (S h))))%bool.
Lemma critb8D_eq P T D : critb8D P T D = critb8 P T D.
Proof. unfold critb8D, critb8. rewrite !critbHD_eq. reflexivity. Qed.
Fixpoint borrowZ2 (T e : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := rd T e in
           if d =? 0 then option_map S (borrowZ2 T (e + 2) f) else if (d =? 1) || (d =? 3) then Some O else None
  end.
Lemma borrowZ2_eq fuel : forall T e, borrowZ2 T e fuel = borrowZ T (2 ^ e) fuel.
Proof.
  induction fuel as [|f IH]; intros T e; [reflexivity|]. cbn [borrowZ2 borrowZ].
  rewrite rd_eq, pow_e2, IH. reflexivity.
Qed.
Definition patOK83 (T e : N) (fuel : nat) : bool :=
  let t := rd T e in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match lin3c1_cchild.borrowC2 T (e + 2) fuel with Some _ => true | None => false end
  else false.
Lemma patOK83_eq T e fuel : patOK83 T e fuel = patOK8 T (2 ^ e) fuel.
Proof. unfold patOK83, patOK8. rewrite rd_eq, pow_e2, lin3c1_cchild.borrowC2_eq. reflexivity. Qed.
Lemma pow4_2 k : 4 ^ k = 2 ^ (2 * k).
Proof. rewrite N.pow_mul_r. reflexivity. Qed.
Lemma isP4_LpN p : (1 <= p)%nat -> isP4 (6 * LpN p) = Some (LpN p).
Proof.
  intro Hp. unfold isP4.
  replace (6 * LpN p / 6) with (LpN p) by (rewrite N.mul_comm, N.div_mul; [reflexivity|discriminate]).
  pose proof (lin3e0_fastphi.LpN_q p) as Hq. rewrite Hq, pow4_2, N.log2_pow2 by lia.
  rewrite !N.eqb_refl.
  replace (N.even (2 * N.of_nat (S p))) with true by (symmetry; apply N.even_spec; exists (N.of_nat (S p)); reflexivity).
  replace (4 <=? 2 * N.of_nat (S p)) with true by (symmetry; apply N.leb_le; lia).
  reflexivity.
Qed.
Definition isP4E (G : N) : option (N * N) :=
  let X := G + 2 in
  let e1 := N.log2 X in
  if ((X =? N.shiftl 1 e1) && N.odd e1 && (5 <=? e1))%bool
  then Some (lin3e0_fastphi.LpF (N.to_nat (N.div2 e1) - 1), N.pred e1) else None.
Lemma isP4E_eq G :
  isP4E G = match isP4 G with Some Lj => Some (Lj, N.log2 (3 * Lj + 1)) | None => None end.
Proof.
  unfold isP4E. cbv zeta.
  destruct ((G + 2 =? N.shiftl 1 (N.log2 (G + 2))) && N.odd (N.log2 (G + 2)) && (5 <=? N.log2 (G + 2)))%bool eqn:E.
  - apply andb_prop in E as [E H5]. apply andb_prop in E as [EX Ho].
    apply N.eqb_eq in EX. apply N.leb_le in H5. rewrite N.shiftl_1_l in EX.
    set (e1 := N.log2 (G + 2)) in *.
    pose proof (N.div2_odd e1) as Hd. rewrite Ho in Hd. cbn [N.b2n] in Hd.
    set (m := N.div2 e1) in *.
    assert (Hm : 2 <= m) by lia.
    set (p := (N.to_nat m - 1)%nat).
    assert (Em : m = N.of_nat (S p)) by (unfold p; lia).
    pose proof (lin3e0_fastphi.LpN_q p) as Hq. rewrite <- Em in Hq.
    assert (HG : G = 6 * LpN p).
    { rewrite Hd, N.pow_add_r, <- pow4_2 in EX. change (2 ^ 1) with 2 in EX. lia. }
    rewrite HG, isP4_LpN by (unfold p; lia). rewrite lin3e0_fastphi.LpF_eq.
    rewrite Hq, pow4_2, N.log2_pow2 by lia. f_equal. f_equal. lia.
  - destruct (isP4 G) as [Lj|] eqn:E4; [|reflexivity]. exfalso.
    destruct (isP4_spec _ _ E4) as (j & EL & EG).
    pose proof (lin3e0_fastphi.LpN_q (S j)) as Hq.
    assert (EX : G + 2 = 2 ^ (2 * N.of_nat (S (S j)) + 1)).
    { rewrite N.pow_add_r, <- pow4_2. change (2 ^ 1) with 2. lia. }
    rewrite EX, N.log2_pow2, N.shiftl_1_l, N.eqb_refl in E by lia.
    replace (N.odd (2 * N.of_nat (S (S j)) + 1)) with true in E
      by (symmetry; apply N.odd_spec; exists (N.of_nat (S (S j))); reflexivity).
    replace (5 <=? 2 * N.of_nat (S (S j)) + 1) with true in E by (symmetry; apply N.leb_le; lia).
    discriminate.
Qed.
Definition fastStep8D (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match isP4E G with
  | Some (Lj, e) =>
    let T := 3 * rho - D in
    let rho' := rho - 2 * Lj in
    let D' := Dnext b D in
    let T' := 3 * rho' - D' in
    if (lin3c1_cchild.patOK3 T e && isDDp b && critbD P T' D')%bool then Some (2 * Lj, 4 * rho' - D', D')
    else if (patOK83 T e P && isDDp b && critb8D P T' D')%bool then Some (2 * Lj, 4 * rho' - D', D')
    else if (rd T e <=? 1) && isDDp b then
      match borrowZ2 T (e + 2) P with
      | Some _ =>
        let k1 := 2 * Lj - 1 in
        let rho2 := rho - k1 in
        let D2 := Dnext b D + 3 in
        if critb8D P (3 * rho2 - D2) D2 then Some (k1, 4 * rho2 - D2, D2) else None
      | None => None
      end
    else None
  | None => None
  end.
Lemma fastStep8D_eq P rho D b G : fastStep8D P rho D b G = fastStep8 P rho D b G.
Proof.
  unfold fastStep8D, fastStep8, fastStep, fastStepC, fastStepZ. rewrite isP4E_eq.
  destruct (isP4 G) as [Lj|] eqn:E; [|reflexivity]. cbv zeta.
  pose proof (lin3c1_cchild.isP4_pow G Lj E) as HQ.
  set (e := N.log2 (3 * Lj + 1)) in *.
  rewrite lin3c1_cchild.patOK3_eq, patOK83_eq, rd_eq, borrowZ2_eq, <- pow_e2, critbD_eq, !critb8D_eq, <- HQ.
  destruct (patOK (3 * rho - D) (3 * Lj + 1) && isDDp b && critb P (3 * (rho - 2 * Lj) - Dnext b D) (Dnext b D))%bool;
    [reflexivity|].
  destruct (patOK8 (3 * rho - D) (3 * Lj + 1) P && isDDp b && critb8 P (3 * (rho - 2 * Lj) - Dnext b D) (Dnext b D))%bool;
    reflexivity.
Qed.
Definition chFD (P : nat) (f : fstate) (R : list run) : option (N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := f in
  match R with
  | (S0, G) :: (S1, m) :: (S0, h) :: R' =>
    if ((m =? 6)%N && (8 <? h)%N)%bool then
      match fastStep8D P rho Dv b G with
      | Some (k1, rho2, D2) => Some ((3 * k1)%N, ((4 * LP + 1)%N, xm, rho2, D2, pDp), pushn S0 h R')
      | None => None
      end
    else None
  | _ => None
  end.
Lemma chFD_eq P f R : chFD P f R = chF P f R.
Proof.
  unfold chFD, chF. destruct f as [[[[LP xm] rho] Dv] b].
  destruct R as [|[[] G] [|[[] m] [|[[] h] R']]]; try reflexivity.
  rewrite fastStep8D_eq. reflexivity.
Qed.
Definition chOD (F : fam) (f : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match F, f with
  | FO P tE, Some f0 =>
    match chFD P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FO (S P) tE, sOf xm2 LP2 rho2, f2, R2)
    | None => None
    end
  | FE P tE, Some f0 =>
    match chFD P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FE (S P) tE, rho2, f2, R2)
    | None => None
    end
  | _, _ => None
  end.
Lemma chOD_eq F f R : chOD F f R = chO F f R.
Proof.
  unfold chOD, chO. destruct F as [P T|P T|P|P]; try reflexivity; destruct T; try reflexivity;
    destruct f as [f0|]; try reflexivity; rewrite chFD_eq; reflexivity.
Qed.
Definition absFD (F : fam) (a : fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := a in
  match famPT F with
  | Some P =>
    match R with
    | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
      if ((m =? 6)%N && (4 <=? H)%N && (2 <=? P)%nat && isDp b)%bool then
        match fastStep8D P rho Dv pDp (G + 4) with
        | Some (k1, rho2, D2) =>
          let LP2 := (4 * LP + 1)%N in
          Some ((3 * k1)%N, famS F, (vOf (famS F) xm LP2 rho2 - 1)%N, (LP2, xm, rho2, D2, pDp), pushn S0 (H - 4) R')
        | None => None
        end
      else None
    | _ => None
    end
  | None => None
  end.
Lemma absFD_eq F a R : absFD F a R = absF F a R.
Proof.
  unfold absFD, absF. destruct a as [[[[LP xm] rho] Dv] b]. destruct (famPT F) as [P|]; [|reflexivity].
  destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try reflexivity.
  rewrite fastStep8D_eq. reflexivity.
Qed.
Definition absOD (F : fam) (a : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match a with Some a0 => absFD F a0 R | None => None end.
End lin3c4_cdiv.

Module lin3c4_cvd.
Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s5_vdesc.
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
End lin3c4_cvd.

Module lin3e47_chain.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_blk lin3s7_child lin3s8_chain lin3s8_absorb lin3r13_tlaw
 lin3r13_train lin3r14_win lin3r14_train lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_train lin3s11_chain.
Definition blkH (P : nat) (rho : N) : list ps :=
  if Nat.ltb lin3e0_fastphi.K0 P then
    let ds0 := lin3e0_fastphi.digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0%N (S P - length ds0) in
      let jm := lin3e0_fastphi.fnz ds 0 in
      match lin3e1b_fastphi2.walkF (rev_append ds []) P jm (lin3e0_fastphi.lowv ds lin3e0_fastphi.K0) false 0 (P - lin3e0_fastphi.K0) (Nat.leb P jm) (P - jm) with
      | Some (ws, m, dl) => ws ++ blkN lin3e0_fastphi.K0 ((lin3e0_fastphi.Vm ds m lin3e0_fastphi.K0 - dl - 1) / 3)
      | None => lin3s10_blk.blkE P rho
      end
    else lin3s10_blk.blkE P rho
  else blkN P rho.
Lemma blkH_eq P rho : blkH P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  assert (E : lin3s10_blk.blkE P rho = blkN P rho)
    by (rewrite lin3s10_blk.blkE_eq, lin3e1b_fastphi2.blkW2_eq; apply lin3e0_fastphi.blkW_eq).
  unfold blkH. rewrite E. exact eq_refl.
Qed.
Definition phiONH (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkH P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkH P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkH P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Definition phiVO_hwNH (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkH P (lin3e0_fastphi.LpF P - 1))
  else if (s <=? lin3e0_fastphi.LpF P)%N then ([1%nat], blkH P (s - 1)) else ([0%nat], blkH P (s - lin3e0_fastphi.LpF P - 1)).
Definition phiFNH (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dg (blkH P s) ++ [0])%nat, T)
  | FO P T => (phiONH P s, T)
  | FVE P => (vbody [] (blkH P s), vtail (blkH P s))
  | FVO P => (vbody (fst (phiVO_hwNH P s)) (snd (phiVO_hwNH P s)), vtail (snd (phiVO_hwNH P s)))
  end.
Theorem phiFNH_eq Fm s : phiFNH Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH lin3e1b_fastphi2.phiFNW2];
    unfold phiONH, phiVO_hwNH, lin3e1b_fastphi2.phiENW2, lin3e1b_fastphi2.phiONW2, lin3e1b_fastphi2.phiVENW2,
      lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2;
    rewrite ?blkH_eq; exact eq_refl.
Qed.
Definition winOKD (u : N) (j : nat) : bool :=
  negb (lin3c4_cdiv.rd u (2 * N.of_nat j) =? 3)%N && okb (lin3c4_cdiv.lowWD u j).
Lemma winOKD_eq u j : winOKD u j = winOK u j.
Proof. unfold winOKD, winOK. rewrite lin3c4_cdiv.rd4_eq, lin3c4_cdiv.lowWD_eq. exact eq_refl. Qed.
Definition winAnyD (nlo nhi : nat) (Dlo : N) (u : N) : bool :=
  existsb (fun j => validJ nlo nhi Dlo j && winOKD u j)
          [jl nhi; S (jl nhi); S (S (jl nhi)); S (S (S (jl nhi)))].
Lemma winAnyD_eq nlo nhi Dlo u : winAnyD nlo nhi Dlo u = winAny nlo nhi Dlo u.
Proof. unfold winAnyD, winAny. cbn [existsb]. rewrite !winOKD_eq. exact eq_refl. Qed.
Lemma forallb_ext' {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intro H. induction l as [|a l IH]; [exact eq_refl|]. cbn [forallb]. rewrite H, IH. exact eq_refl. Qed.
Definition trainChkND (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := (D + 2 - bD b)%N in
  let J := Jw P M in
  (Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0)%N &&
   (SzN (p0 - (M - 1)) (M - 1) <=? 4 ^ N.of_nat (M - 1) * (T0 + bD b))%N &&
   forallb (fun k => winAnyD (P + k) (P + k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) &&
   (if Nat.leb M J then true else
      winAnyD P (P + M) Dlo 0 && forallb (fun p => winAnyD P (P + M) Dlo (Z.to_N (vwin p J)))
                                    (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))))%bool.
Lemma trainChkND_eq P T0 D b p0 M : trainChkND P T0 D b p0 M = trainChkN P T0 D b p0 M.
Proof.
  unfold trainChkND, trainChkN. cbv zeta.
  rewrite (forallb_ext' (fun k => winAnyD (P + k) (P + k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k)))
                        (fun k => winAny (P + k) (P + k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k))))
    by (intro k; apply winAnyD_eq).
  rewrite winAnyD_eq.
  rewrite (forallb_ext' (fun p => winAnyD P (P + M) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M))))
                        (fun p => winAny P (P + M) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M)))))
    by (intro k; apply winAnyD_eq).
  exact eq_refl.
Qed.
Definition trainStepW (F : fam) (f : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := f in
  if (isChainFam F && trainChkND (fsP F) (3 * rho - Dv) Dv b p0 k)%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv b p0 k in
    let F' := famSn k F in
    let LP' := lin3e0_fastphi.LpF (fsP F + k) in
    Some (gS2C p0 k + Dv - Dv' - bD b, F', vOf F' xm LP' rho', (LP', xm, rho', Dv', pDp))%N
  else None.
Lemma trainStepW_eq F f p0 k : trainStepW F f p0 k = trainStep F f p0 k.
Proof. destruct f as [[[[LP xm] rho] Dv] b]. unfold trainStepW, trainStep. rewrite trainChkND_eq. exact eq_refl. Qed.
End lin3e47_chain.

Module lin3e47_frame.
Import lin3s14_fdesc lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc lin3s21_fold
 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s18_vdesc lin3s11_chain lin3b2_fast lin3s13_fdacc
 lin3e46_kern lin3e47_chain lin3s14_ffast.
Definition orF (m1 m2 : lsmac) : lsmac := fun x => match m1 x with Some r => Some r | None => m2 x end.
Lemma orF_sound m1 m2 : LSound m1 -> LSound m2 -> LSound (orF m1 m2).
Proof. intros H1 H2 x y k. unfold orF. destruct (m1 x) as [[y1 k1]|] eqn:E; [intro H; injection H as <- <-; exact (H1 _ _ _ E)|apply H2]. Qed.
Definition fo (m : lsmac) : lsmac := fun x => match m x with Some (y, k) => Some (foldL foldMin y, k) | None => None end.
Lemma fo_sound m : LSound m -> LSound (fo m).
Proof. intros H x y k. unfold fo. destruct (m x) as [[y1 k1]|] eqn:E; [|discriminate]. intro H1. injection H1 as <- <-. rewrite foldL_den. exact (H _ _ _ E). Qed.
Ltac dm := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
Lemma mklmvS_appL' q LL s RR v X : mklmvS (q, LL, s, RR) = Some v -> len2 LL = true ->
  mklmvS (appL (q, LL, s, RR) X) = Some (setL0 v (vL0 v ++ X)).
Proof.
  intros H HL. apply len2_spec in HL. cbn [appL]. destruct q, s; cbn [mklmvS] in *; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E; [|discriminate]. rewrite (left_split_app _ _ _ X E HL).
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|]; try discriminate.
  destruct (strip _ RR) as [R'|]; [|discriminate]. injection H as <-. reflexivity.
Qed.
Lemma sweep_left c c' k X : lin3s12_sweep.try_sweep3F c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate. cbn [lin3s12_sweep.try_sweep3F].
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
  assert (H : lin3s12_sweep.try_sweep3F (B, LL ++ X, S0, RR) =
              Some ((B, lin3s4_sweep3.pushOuts ms (LL ++ X), S0, pushn S0 (g - 1) R'), N.of_nat (lin3s4_sweep3.cnt ms)))
    by (cbn [lin3s12_sweep.try_sweep3F]; rewrite E; reflexivity).
  pose proof (lin3e4_loc.try_sweep3F_sound _ _ _ H) as R. cbn [appL].
  eapply LB_eq; [reflexivity| |exact R].
  rewrite !denote_eq, den_app, !lin3s4_sweep3.pushOuts_den, den_app. reflexivity.
Qed.
Definition sweepT (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) => match lin3s12_sweep.try_sweep3F c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Lemma sweepT_sound : LSound sweepT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [sweepT].
  destruct (lin3s12_sweep.try_sweep3F c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (sweep_left _ _ _ _ E).
Qed.
Definition vdescT (vmin : nat) (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
    match mklmv c with
    | Some v =>
      match vR v, vdec v with
      | [], Some (FVO P1, s0) =>
        if ((vmin <=? P1)%nat && (2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
            list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
            tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool then
          Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                 LTok (S lin3s3_vdesc.vfin) (P1 - 2) :: LRuns (lin3s3_ret.stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v) :: ZL), (s0 + 1)%N)
        else None
      | _, _ => None
      end
    | None => None
    end
    else None
  | _ => None
  end.
Lemma vdescT_sound vmin : LSound (vdescT vmin).
Proof.
  intros [[c Z] ZL] y k. destruct Z as [|z Z]; [|discriminate]. destruct c as [[[q LL] s] RR]. cbn [vdescT].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (vR v) eqn:ER; [|discriminate].
  destruct (vdec v) as [[[P T'|P T'|P|P1] s0]|] eqn:ED; try discriminate.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:Eb; [|discriminate] end.
  intro H. injection H as <- <-.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  assert (E : vdescSP vmin ((appL (q, LL, s, RR) (matL ZL), []), []) =
              Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                     [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (lin3s3_ret.stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v ++ matL ZL)]), (s0 + 1)%N)).
  { unfold vdescSP. rewrite Ev2. unfold setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. rewrite ER, ED, Eb. reflexivity. }
  pose proof (vdescSP_sound _ _ _ _ E) as R.
  eapply LB_eq; [| |exact R].
  - cbn [sdenL matL appL]. rewrite ?app_nil_r. reflexivity.
  - cbn [sdenL matL]. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
Qed.
Definition peelT : lsmac := orF lin3s21_fold.peelA (fo (orF peelV (orF peelSw lin3s16_abs.peelL))).
Lemma iterV_appL : lin3s15_lift.LocalLV try_iterV_v.
Proof.
  intros v c c2 X. unfold try_iterV_v, try_iter_v, wordShort_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; reflexivity.
Qed.
Definition iterT : lsmac := lin3s15_lift.liftLR try_iterV_v iterG.
Lemma iterT_sound : LSound iterT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s6_guard.try_iterV).
  - exact lin3s6_guard.try_iterV_sound.
  - intros c v H. exact (try_iterV_v_eq c v H).
  - exact iterV_local.
  - exact iterV_appL.
Qed.
Definition LocalLS (g : lmv -> smac) : Prop :=
  forall v c c2 Z X, g (setL0 v (vL0 v ++ X)) (c2, Z) =
    match g v (c, Z) with Some ((c', Z'), k) => Some ((appL c' X, Z'), k) | None => None end.
Definition liftSLv (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Theorem liftSLv_sound g (f : smac) : SMSound f -> (forall c Z v, mklmvS c = Some v -> g v (c, Z) = f (c, Z)) ->
  LocalLS g -> LSound (liftSLv g).
Proof.
  intros Hf Heq HL [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [liftSLv].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (g v _) as [[[c1 Z1] k1]|] eqn:Eg; [|discriminate]. intro H. injection H as <- <- <- <-.
  pose proof (mklmvS_appL' _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (HL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) Z (matL ZL)) as E2. rewrite Eg in E2.
  rewrite (Heq _ _ _ Ev2) in E2. exact (Hf _ _ _ E2).
Qed.
Lemma junc2_appL : lin3s15_lift.LocalLV try_junc_v2.
Proof.
  intros v c c2 X. unfold try_junc_v2, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition juncT (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmv c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncT_sound : LSound juncT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [juncT].
  destruct (smallRuns Z); [|discriminate]. cbv zeta. destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (appR (q, LL, s, RR) (matI Z))) as [v|] eqn:Ev; [|discriminate].
  destruct (try_junc_v2 v (appR (q, LL, s, RR) (matI Z))) as [[c1 k1]|] eqn:EJ; [|discriminate].
  intro H. injection H as <- <- <- <-.
  cbn [appR] in Ev. pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (junc2_appL v (appR (q, LL, s, RR) (matI Z)) (appL (q, LL, s, RR ++ matI Z) (matL ZL)) (matL ZL)) as E2.
  rewrite EJ in E2. cbn [option_map appLk fst snd] in E2.
  rewrite try_junc_v2_eq, (try_junc_v_eq _ _ Ev2) in E2.
  pose proof (lin3r3_macro.try_junc_sound _ _ _ E2) as R.
  cbn [sdenL]. unfold sden. cbn [matI]. rewrite appR_nil. exact R.
Qed.
Definition addLR (ZL1 : list litem) (X : list run) : list litem :=
  match ZL1 with [t; LRuns l] => [t; LRuns (l ++ X)] | _ => ZL1 end.
Lemma fdescF_appL v c c2 X : try_fdescS (setL0 v (vL0 v ++ X)) c2 =
  match try_fdescS v c with Some (c1, ZL1) => Some (c1, addLR ZL1 X) | None => None end.
Proof.
  unfold try_fdescS, fdesc_outS, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; cbn [addLR]; rewrite <- ?app_assoc; reflexivity.
Qed.
Definition fdescBl (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmv c with
      | Some v => match try_fdescS v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBl_sound : LSound fdescBl.
Proof.
  intros [[c Z] ZL] y k. destruct Z as [|z Z]; [|discriminate]. destruct c as [[[q LL] s] RR]. cbn [fdescBl].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (try_fdescS v (q, LL, s, RR)) as [[c1 [|t [|[l|a m] [|z3 ZL3]]]]|] eqn:E; try discriminate.
  intro H. injection H as <- <-.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (fdescF_appL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) (matL ZL)) as E2. rewrite E in E2. cbn [addLR] in E2.
  assert (EF : fdescL (appL (q, LL, s, RR) (matL ZL), []) = Some (((c1, []), [t; LRuns (l ++ matL ZL)]), 0%N)).
  { unfold fdescL. rewrite Ev2, E2. reflexivity. }
  pose proof (fdescL_sound _ _ _ EF) as R.
  eapply LB_eq; [| |exact R].
  - cbn [sdenL matL appL]. rewrite ?app_nil_r. reflexivity.
  - destruct t as [lt|at0 mt]; cbn [sdenL matL]; rewrite ?app_nil_r, <- ?app_assoc; reflexivity.
Qed.
Lemma fdescB_appL v c c2 X : try_fdescB_v (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_fdescB_v v c).
Proof.
  unfold try_fdescB_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; try reflexivity. unfold lm_out, appLk. cbn [option_map fst snd appL app]. rewrite <- ?app_assoc. reflexivity.
Qed.
Lemma fdesc13_appL : lin3s15_lift.LocalLV try_fdesc13_vA.
Proof.
  intros v c c2 X. unfold try_fdesc13_vA. rewrite (lin3s15_lift.fdesc12_appL v c c2 X), (fdescB_appL v c c2 X).
  destruct (try_fdescB_v v c); reflexivity.
Qed.
Definition fd13T : lsmac := lin3s15_lift.liftLR try_fdesc13_vA len3.
Lemma fd13T_sound : LSound fd13T.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s9_flev.try_fdesc13).
  - exact lin3s9_flev.try_fdesc13_sound.
  - exact try_fdesc13_vA_ok.
  - exact fdesc13_local.
  - exact fdesc13_appL.
Qed.
Lemma contact_appL : lin3s15_lift.LocalLV try_contact_v.
Proof.
  intros v c c2 X. unfold try_contact_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition contactT : lsmac := lin3s15_lift.liftLR try_contact_v contactG.
Lemma contactT_sound : LSound contactT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s3_contact.try_contact).
  - exact lin3s3_contact.try_contact_sound.
  - intros c v H. exact (try_contact_v_eq c v H).
  - exact contact_local.
  - exact contact_appL.
Qed.
Lemma ddj_appL : lin3s15_lift.LocalLV try_ddj_v.
Proof.
  intros v c c2 X. unfold try_ddj_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition ddjT : lsmac := lin3s15_lift.liftLR try_ddj_v ddjG.
Lemma ddjT_sound : LSound ddjT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s6_dd.try_ddj).
  - exact lin3s6_dd.try_ddj_sound.
  - intros c v H. exact (try_ddj_v_eq c v H).
  - exact ddj_local.
  - exact ddj_appL.
Qed.
Definition sweepRT (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match sweepR (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end end.
Lemma sweepRT_sound : LSound sweepRT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [sweepRT]. destruct (sweepR (c, Z)) as [[[c1 Z1] k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate. cbn [sweepR] in E.
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|] eqn:E1; [|discriminate].
  destruct (lin3s14_rmac2.rlen 2 R') eqn:HL; [|discriminate]. injection E as <- <- <-.
  assert (H : sweepR ((B, LL ++ matL ZL, S0, RR), Z) =
              Some (((B, lin3s4_sweep3.pushOuts ms (LL ++ matL ZL), S0, pushn S0 (g - 1) R'), Z), N.of_nat (lin3s4_sweep3.cnt ms)))
    by (cbn [sweepR]; rewrite E1, HL; reflexivity).
  pose proof (sweepR_sound _ _ _ H) as R. cbn [sdenL appL].
  eapply LB_eq; [reflexivity| |exact R].
  unfold sden. cbn [appR]. rewrite !denote_eq. repeat rewrite den_app. rewrite !lin3s4_sweep3.pushOuts_den. repeat rewrite den_app. reflexivity.
Qed.
Definition e_fb : lsmac := orF lin3s15_lift.fbLR m9fbL.
Definition e_loc : lsmac := orF locL locB.
Lemma e_fb_sound : LSound e_fb.   Proof. apply orF_sound; [exact lin3s15_lift.fbLR_sound|exact m9fbL_sound]. Qed.
Lemma e_loc_sound : LSound e_loc. Proof. apply orF_sound; [exact locL_sound|exact locB_sound]. Qed.
Lemma peelT_sound : LSound peelT.
Proof.
  apply orF_sound; [exact lin3s21_fold.peelA_sound|]. apply fo_sound. repeat apply orF_sound;
    [exact peelV_sound|exact peelSw_sound|exact lin3s16_abs.peelL_sound].
Qed.
Lemma e_sw_sound : LSound (orF sweepRT sweepT).
Proof. apply orF_sound; [exact sweepRT_sound|exact sweepT_sound]. Qed.
End lin3e47_frame.

Module lin3s17_place.
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3c3_marker lin3d25_train lin3d27_death lin3e12_place lin3s11_tape
 lin3s14_ltape lin3s17_cross lin3s17_fast.
Lemma dtr_train p : forall w, trainR (dtr (S p)) (mk6 *> w) = mk6 *> trainS p p w.
Proof.
  induction p as [|p IH]; intro w; [reflexivity|].
  rewrite dtr_S. cbn [trainR trainS Nat.pred]. rewrite IH.
  replace (N.to_nat (6 * LpN (S p))) with (6 * Lp (S p))%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
Definition placeRuns (P : nat) (g : N) (Rt : list run) : list run :=
  (S0, (6 * LpN P + 2)%N) :: (S1, 6%N) ::
  regRuns (P - 1) (P - 1) ++ [(S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma placeRuns_den P g Rt z : (1 <= P)%nat ->
  den (placeRuns P g Rt) z =
  [S0]^^(6 * Lp P + 2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt z).
Proof.
  intro HP. destruct P as [|p]; [lia|]. rewrite dtr_train. unfold placeRuns.
  replace (S p - 1)%nat with p by lia.
  cbn [den]. rewrite den_app, regRuns_den.
  replace (N.to_nat (6 * LpN (S p) + 2)) with (6 * Lp (S p) + 2)%nat by (rewrite LpN_eq; lia).
  reflexivity.
Qed.
Definition placeBf (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOfF (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOfF (S P) s) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Lemma placeBf_eq P s G : placeBf P s G = placeB P s G.
Proof. unfold placeBf, placeB. rewrite bOfF_eq, lin3s9_uo.UoQ_eq. reflexivity. Qed.
Definition placeMove (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000))%nat then
      match placeBf P s G with
      | Some g => Some ((((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, placeRuns P g Rt), Z), []), P)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem placeMove_sound x y k : placeMove x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMove. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P) && (P <=? 70000))%nat eqn:EPb; [|discriminate].
  apply andb_prop in EPb as [HP _]. apply Nat.leb_le in HP. rewrite placeBf_eq.
  destruct (placeB P s G) as [g|] eqn:EP; [|discriminate]. intro H. apply some2 in H as [<- <-].
  pose proof (e12_placeB P s n G g (den L0 0inf) (den Rt (den (matI Z) 0inf)) HP EP) as Run.
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA).
  rewrite sdenL_eq. cbn [matL]. rewrite stackN_den, (placeRuns_den P g Rt _ HP). cbn [map den].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  apply progress_evstep. exact Run.
Qed.
End lin3s17_place.

Module lin3s17_sim.
Import lin3r_rules lin3b2_sim.
Lemma ev_LB a b : a -[tm]->* b -> LB a b 0.
Proof. intro H. apply multistep_evstep_iff in H as (t & R). exists t. split; [cbn; lia|exact R]. Qed.
End lin3s17_sim.

Module lin3s18_place.
Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3e12_place lin3s11_tape lin3s14_ltape lin3s17_cross lin3s17_fast lin3s17_place.
Lemma matI_runs X : forall Z, matI (map TRun X ++ Z) = X ++ matI Z.
Proof. induction X as [|r X IH]; intro Z; [reflexivity|]. cbn [map app matI]. rewrite IH. reflexivity. Qed.
Definition placeTail (g : N) (Rt : list run) : list run := [(S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Definition placeOutS (P : nat) (s n g : N) (L0 Rt : list run) (Z : list titem) : lscfg :=
  (((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, [(S0, (6 * LpN P + 2)%N); (S1, 6%N)]),
    TReg (P - 1) (P - 1) :: map TRun (placeTail g Rt) ++ Z), []).
Lemma placeOutS_den P s n g L0 Rt Z :
  sdenL (placeOutS P s n g L0 Rt Z) =
  sdenL ((((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, placeRuns P g Rt), Z), []) : lscfg).
Proof.
  unfold placeOutS, placeRuns. rewrite !sdenL_eq.
  change (matI (TReg (P - 1) (P - 1) :: map TRun (placeTail g Rt) ++ Z)) with (regRuns (P - 1) (P - 1) ++ matI (map TRun (placeTail g Rt) ++ Z)).
  rewrite matI_runs. unfold placeTail. cbn [den]. rewrite !den_app. cbn [den app]. rewrite ?den_app. reflexivity.
Qed.
Definition placeMoveSP (pmin : nat) (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (pmin <=? P))%nat%bool then
      match placeBf P s G with
      | Some g => Some (placeOutS P s n g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem placeMoveSP_sound pmin x y k : placeMoveSP pmin x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMoveSP. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P) && (pmin <=? P))%nat%bool eqn:HP0; [|discriminate]. apply andb_prop in HP0 as [HP _].
  apply Nat.leb_le in HP. rewrite placeBf_eq.
  destruct (placeB P s G) as [g|] eqn:EP; [|discriminate]. intro H. apply some2 in H as [<- <-].
  pose proof (e12_placeB P s n G g (den L0 0inf) (den Rt (den (matI Z) 0inf)) HP EP) as Run.
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), placeOutS_den.
  rewrite sdenL_eq. cbn [matL]. rewrite stackN_den, (placeRuns_den P g Rt _ HP). cbn [map den].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  apply progress_evstep. exact Run.
Qed.
Definition placeMin : nat := 70001.
Definition placeMoveS : lscfg -> option (lscfg * nat) := placeMoveSP placeMin.
Theorem placeMoveS_sound x y k : placeMoveS x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. apply placeMoveSP_sound. Qed.
End lin3s18_place.

Module lin3c6_eng.
Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3s11_tape lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s14_rmac1 lin3s16_ctrain
 lin3s17_sim lin3s17_cross lin3s17_fast lin3s17_place lin3s18_place lin3s19_end lin3s21_fold lin3e47_frame.
Definition evm (f : lscfg -> option (lscfg * nat)) : lsmac := fun x => match f x with Some (y, _) => Some (y, 0%N) | None => None end.
Lemma evm_sound f : (forall x y k, f x = Some (y, k) -> sdenL x -[tm]->* sdenL y) -> LSound (evm f).
Proof.
  intros Hf x y k. unfold evm. destruct (f x) as [[y' k']|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
  apply ev_LB. exact (Hf _ _ _ E).
Qed.
Definition placeOutT (P : nat) (Y g : N) (L0 Rt : list run) (Z : list titem) : lscfg :=
  (((C, stackN [2; Y]%N ++ L0, S1, [(S0, (6 * LpN P + 2)%N); (S1, 6%N)]),
    TReg (P - 1) (P - 1) :: TRun (S0, 6%N) :: TRun (S1, 12%N) :: TRun (S0, 1%N) :: TRun (S1, 2%N) :: finT foldMin (foldR foldMin ((S0, g) :: Rt) Z)), []).
Lemma placeT_den P Y g L0 Rt Z :
  sdenL (placeOutT P Y g L0 Rt Z) = sdenL (((C, stackN [2; Y]%N ++ L0, S1, placeRuns P g Rt), Z), []).
Proof.
  unfold placeOutT. rewrite !sdenL_eq. f_equal. f_equal.
  cbn [matI]. rewrite finT_mat, foldR_mat, <- !den_app. f_equal.
  unfold placeRuns. cbn [app]. rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.
Definition placeMoveT (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000) && (foldMin <=? P - 1))%nat then
      match placeBf P s G with
      | Some g => Some (placeOutT P (6 + 3 * s + n)%N g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem placeMoveT_sound x y k : placeMoveT x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMoveT. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P) && (P <=? 70000) && (foldMin <=? P - 1))%nat eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _].
  destruct (placeBf P s G) as [g|] eqn:Eg; [|discriminate]. intro H. injection H as <- <-.
  rewrite placeT_den. apply (placeMove_sound x _ P). unfold placeMove. rewrite EA, Eb, Eg. reflexivity.
Qed.
End lin3c6_eng.

Module lin3c7_blk.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s9_blk lin3s10_blk lin3s22_wide.
Local Open Scope N_scope.
Definition okCD (P : nat) (w : list ps) : bool :=
  if nfb w then lin3c4_cdiv.critb8D P (TvF w) (sD w)
  else match rv w with
       | pDp :: ru => let u := rv ru in (nfb u && lin3c4_cdiv.critb8D (P - 1) (TvF u) (sD u))%bool
       | _ => false
       end.
Lemma okCD_eq P w : okCD P w = okC P w.
Proof. unfold okCD, okC. rewrite !lin3c4_cdiv.critb8D_eq. destruct (nfb w); [reflexivity|]. destruct (rv w) as [|[] ru]; try reflexivity. cbv zeta. rewrite lin3c4_cdiv.critb8D_eq. reflexivity. Qed.
Definition checkWD (P : nat) (rho : N) (w : list ps) : bool :=
  (Nat.eqb (length w) P && (TvF w + sD w =? 3 * rho) && okCD P w)%bool.
Lemma checkWD_eq P rho w : checkWD P rho w = checkW P rho w.
Proof. unfold checkWD, checkW. rewrite okCD_eq. reflexivity. Qed.
Definition candD (P : nat) (y : N) : list ps :=
  let ds := digN (N.shiftr y 2) in
  map pairOf (rv (ds ++ repeat 0 (P - length ds)%nat)).
Lemma candD_eq P y : candD P y = cand P y.
Proof. unfold candD, cand. rewrite (N.shiftr_div_pow2 y 2). reflexivity. Qed.
Definition candsD (P : nat) (rho : N) : list (list ps) :=
  let y := 3 * rho in
  let w0 := candD P y in
  let w1 := candD P (y - sD w0) in
  let w2 := candD P (y - sD w1) in
  let w3 := candD P (y - sD (frz w2)) in
  [w2; frz w2; w3; frz w3].
Lemma candsD_eq P rho : candsD P rho = cands P rho.
Proof. unfold candsD, cands. cbv zeta. rewrite !candD_eq. reflexivity. Qed.
Fixpoint firstOKD (P : nat) (rho : N) (ws : list (list ps)) : option (list ps) :=
  match ws with
  | [] => None
  | w :: ws' => if checkWD P rho w then Some w else firstOKD P rho ws'
  end.
Lemma firstOKD_eq P rho ws : firstOKD P rho ws = firstOK P rho ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn [firstOKD firstOK]. rewrite checkWD_eq, IH. reflexivity. Qed.
Definition blkMidChkD (P k : nat) (rho : N) (u : list ps) : option (list ps) :=
  if (Nat.eqb (length u + k) P && nfb u)%bool then
    let b := valTop u k in
    if b <=? rho then
      let r := rho - b in
      if r <? LpN k then
        match nfAbove 64 k r with
        | Some v' =>
          if (Nat.eqb (length v') k && nfb v' && (r <=? valW v') &&
              lin3c4_cdiv.critb8D P (TvF (u ++ v')) (sD (u ++ v')))%bool
          then Some (u ++ blkN k r) else None
        | None => None
        end
      else None
    else None
  else None.
Lemma blkMidChkD_eq P k rho u : blkMidChkD P k rho u = blkMidChk P k rho u.
Proof.
  unfold blkMidChkD, blkMidChk. destruct (_ && _)%bool; [|reflexivity]. cbv zeta.
  destruct (valTop u k <=? rho); [|reflexivity]. destruct (rho - valTop u k <? LpN k); [|reflexivity].
  destruct (nfAbove 64 k (rho - valTop u k)) as [v'|]; [|reflexivity]. rewrite lin3c4_cdiv.critb8D_eq. reflexivity.
Qed.
Definition uCandD (P k : nat) (rho s : N) : list ps :=
  let ds := digN (N.shiftr (3 * rho - s) (2 * N.of_nat (S k))) in
  map pairOf (rv (ds ++ repeat 0 (P - k - length ds)%nat)).
Lemma uCandD_eq P k rho s : uCandD P k rho s = uCand P k rho s.
Proof. unfold uCandD, uCand. rewrite N.shiftr_div_pow2, <- lin3c4_cdiv.pow4_2. reflexivity. Qed.
Definition uCandsD (P k : nat) (rho : N) : list (list ps) :=
  let u1 := uCandD P k rho 0 in
  let u2 := uCandD P k rho (sD u1) in
  let u3 := uCandD P k rho (sD u2) in
  let u4 := uCandD P k rho (sD u3) in
  [u3; u4].
Lemma uCandsD_eq P k rho : uCandsD P k rho = uCands P k rho.
Proof. unfold uCandsD, uCands. cbv zeta. rewrite !uCandD_eq. reflexivity. Qed.
Fixpoint firstMidD (P k : nat) (rho : N) (us : list (list ps)) : option (list ps) :=
  match us with
  | [] => None
  | u :: us' => match blkMidChkD P k rho u with Some w => Some w | None => firstMidD P k rho us' end
  end.
Lemma firstMidD_eq P k rho us : firstMidD P k rho us = firstMid P k rho us.
Proof. induction us as [|u us IH]; [reflexivity|]. cbn [firstMidD firstMid]. rewrite blkMidChkD_eq, IH. reflexivity. Qed.
Fixpoint iterGD (fuel P : nat) (rho y : N) (w : list ps) (fz : bool) : option (list ps) :=
  match fuel with
  | O => None
  | S f =>
    let c := if fz then frz w else w in
    if checkG P rho c then Some c else iterGD f P rho y (candD P (y - sD c)) fz
  end.
Lemma iterGD_eq fuel P rho y : forall w fz, iterGD fuel P rho y w fz = iterG fuel P rho y w fz.
Proof. induction fuel as [|f IH]; intros w fz; [reflexivity|]. cbn [iterGD iterG]. cbv zeta. rewrite candD_eq, IH. reflexivity. Qed.
Definition firstGD (P : nat) (rho : N) : option (list ps) :=
  let y := 3 * rho in
  match iterGD 5 P rho y (candD P y) false with
  | Some w => Some w
  | None => iterGD 6 P rho y (candD P y) true
  end.
Lemma firstGD_eq P rho : firstGD P rho = firstG P rho.
Proof. unfold firstGD, firstG. cbv zeta. rewrite !iterGD_eq, !candD_eq. reflexivity. Qed.
Definition blkDD (P : nat) (rho : N) : list ps :=
  match blkTop P rho with
  | Some w => w
  | None =>
    match firstOKD P rho (candsD P rho) with
    | Some w => w
    | None =>
      match firstMidD P KMID rho (uCandsD P KMID rho) with
      | Some w => w
      | None =>
        match firstGD P rho with
        | Some w => w
        | None => lin3e1b_fastphi2.blkW2 P rho
        end
      end
    end
  end.
Lemma blkDD_eq P rho : blkDD P rho = blkD P rho.
Proof. unfold blkDD, blkD. rewrite firstOKD_eq, candsD_eq, firstMidD_eq, uCandsD_eq, firstGD_eq. reflexivity. Qed.
Definition blkED (P : nat) (rho : N) : list ps :=
  match P with
  | S p => if rho =? 0 then pDp :: blkDD p (LpF p - 1) else blkDD P rho
  | O => blkDD P rho
  end.
Theorem blkED_eq P rho : blkED P rho = blkE P rho.
Proof. unfold blkED, blkE. destruct P as [|p]; rewrite ?blkDD_eq; reflexivity. Qed.
Definition blkH2 (P : nat) (rho : N) : list ps :=
  if Nat.ltb lin3e0_fastphi.K0 P then
    let ds0 := lin3e0_fastphi.digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0%N (S P - length ds0) in
      let jm := lin3e0_fastphi.fnz ds 0 in
      match lin3e1b_fastphi2.walkF (rev_append ds []) P jm (lin3e0_fastphi.lowv ds lin3e0_fastphi.K0) false 0 (P - lin3e0_fastphi.K0) (Nat.leb P jm) (P - jm) with
      | Some (ws, m, dl) => ws ++ blkN lin3e0_fastphi.K0 ((lin3e0_fastphi.Vm ds m lin3e0_fastphi.K0 - dl - 1) / 3)
      | None => blkED P rho
      end
    else blkED P rho
  else blkN P rho.
Lemma blkH2_eqH P rho : blkH2 P rho = lin3e47_chain.blkH P rho.
Proof. unfold blkH2, lin3e47_chain.blkH. rewrite blkED_eq. reflexivity. Qed.
Lemma blkH2_eq P rho : blkH2 P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. rewrite blkH2_eqH. apply lin3e47_chain.blkH_eq. Qed.
End lin3c7_blk.

Module lin3e47_fast.
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s20_junc lin3e0_sim7 lin3s10_lm lin3s14_rmac2
 lin3s14_rfdesc lin3s14_fb lin3s11_chain lin3t_round lin3k_phi lin3b2_fast lin3s13_fdacc lin3e47_chain lin3e47_frame lin3s14_ffast lin3s14_fdesc
 lin3s7_blk lin3s7_child lin3s8_chain.
Ltac dmw rw := repeat first [progress rw | match goal with |- context [match ?x with _ => _ end] => destruct x end]; reflexivity.
Definition phiOptW (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH Fm s) else None
  | None => None
  end.
Lemma phiOptW_eq d : phiOptW d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW phiOpt]. rewrite lin3s10_phi.phiFNC_eq, phiFNH_eq. reflexivity. Qed.
Definition mkvW (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeW Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW dec) P (lin3s9_uo.memOKQ P Dg).
Lemma mkvW_eq n L0 Dg T R' : mkvW n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW, mkv. rewrite phiOptW_eq. reflexivity. Qed.
Definition mklmvSW (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvSW_eq c : mklmvSW c = mklmvS c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW, mklmvS. dmw ltac:(rewrite ?mkvW_eq). Qed.
Definition try_iterW (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match lin3s4_iter.itl lin3s4_iter.maxIter (vX v) (vT v) G 0 0 with
    | (Z, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Definition try_iterVW (v : lmv) (c : rcfg) : option (rcfg * N) := if wordShort_v v then try_iterW v c else None.
Lemma try_iterVW_eq v c : try_iterVW v c = try_iterV_v v c.
Proof.
  unfold try_iterVW, try_iterV_v, try_iterW, try_iter_v. destruct (wordShort_v v); [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; [reflexivity| |reflexivity]. rewrite lin3s10_core.itlC_eq. reflexivity.
Qed.
Fixpoint findpN (fuel p q : nat) (qN : N) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then
             if N.leb (3 + (qN - N.of_nat p)) (LpN p) then Some p else findpN f (S p) q qN
           else None
  end.
Lemma findpN_eq fuel : forall p q, findpN fuel p q (N.of_nat q) = lin3s9_fresh.findp fuel p q.
Proof.
  induction fuel as [|f IH]; intros p q; [exact eq_refl|]. cbn [findpN lin3s9_fresh.findp].
  destruct (Nat.ltb_spec p q) as [H|H]; [|exact eq_refl].
  replace (3 + (N.of_nat q - N.of_nat p))%N with (N.of_nat (3 + (q - p))) by lia.
  rewrite IH. exact eq_refl.
Qed.
Definition fbAN (qN : N) (p : nat) : N :=
  (qN - N.of_nat p) + lin3s7_blk.cellsW (blkN p (LpN p - (1 + (qN - N.of_nat p)))).
Definition fbBN (qN : N) (p : nat) : N :=
  (qN - N.of_nat p) + lin3s7_blk.cellsW (blkN p (LpN p - (3 + (qN - N.of_nat p)))).
Definition fbCN (qN : N) (p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + ((qN - N.of_nat p) - 1))))) then 4 else 0.
Definition dBN (qN : N) (p : nat) : Z := (Z.of_N (fbAN qN p) - Z.of_N (fbBN qN p) + Z.of_N (fbCN qN p) - 6)%Z.
Lemma of_nat_sub q p : (N.of_nat q - N.of_nat p)%N = N.of_nat (q - p).
Proof. lia. Qed.
Lemma dBN_eq q p : dBN (N.of_nat q) p = dB q p.
Proof. unfold dBN, dB, fbAN, fbBN, fbCN, fbA, fbB, fbC. rewrite !of_nat_sub. exact eq_refl. Qed.
Lemma fbBN_eq q p : fbBN (N.of_nat q) p = fbB q p.
Proof. unfold fbBN, fbB. rewrite !of_nat_sub. exact eq_refl. Qed.
Definition lvlDN (q : nat) (qN : N) : option Z :=
  match findpN 64 1 q qN with
  | Some p => if N.ltb (N.log2 (fbBN qN p + 6)) (2 * qN + 3) then Some (dBN qN p) else None
  | None => None
  end.
Lemma lvlDN_eq q : lvlDN q (N.of_nat q) = lvlD q.
Proof.
  unfold lvlDN, lvlD. rewrite findpN_eq. destruct (lin3s9_fresh.findp 64 1 q) as [p|]; [|exact eq_refl].
  rewrite fbBN_eq, dBN_eq. replace (2 * N.of_nat q + 3)%N with (N.of_nat (2 * q + 3)) by lia. exact eq_refl.
Qed.
Fixpoint freshDN (fuel q : nat) (qN : N) : option Z :=
  if Nat.ltb q 2 then Some 0%Z else
  match fuel with
  | O => None
  | S f => match lvlDN q qN, freshDN f (q - 1) (qN - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end
  end.
Lemma freshDN_eq fuel : forall q, freshDN fuel q (N.of_nat q) = freshD fuel q.
Proof.
  induction fuel as [|f IH]; intro q; [exact eq_refl|]. cbn [freshDN freshD].
  destruct (Nat.ltb q 2); [exact eq_refl|]. rewrite lvlDN_eq.
  replace (N.of_nat q - 1)%N with (N.of_nat (q - 1)) by lia. rewrite IH. exact eq_refl.
Qed.
End lin3e47_fast.

Module lin3c7_h2.
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_lmove lin3e0_sim7 lin3s10_lm lin3t_round lin3k_phi lin3e47_frame lin3s7_blk
 lin3s7_child lin3s8_chain lin3e47_fast lin3c7_blk.
Definition phiONH2 (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkH2 P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkH2 P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkH2 P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Definition phiVO_hwNH2 (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkH2 P (lin3e0_fastphi.LpF P - 1))
  else if (s <=? lin3e0_fastphi.LpF P)%N then ([1%nat], blkH2 P (s - 1)) else ([0%nat], blkH2 P (s - lin3e0_fastphi.LpF P - 1)).
Definition phiFNH2 (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dg (blkH2 P s) ++ [0])%nat, T)
  | FO P T => (phiONH2 P s, T)
  | FVE P => (vbody [] (blkH2 P s), vtail (blkH2 P s))
  | FVO P => (vbody (fst (phiVO_hwNH2 P s)) (snd (phiVO_hwNH2 P s)), vtail (snd (phiVO_hwNH2 P s)))
  end.
Theorem phiFNH2_eq Fm s : phiFNH2 Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH2 lin3e1b_fastphi2.phiFNW2];
    unfold phiONH2, phiVO_hwNH2, lin3e1b_fastphi2.phiENW2, lin3e1b_fastphi2.phiONW2, lin3e1b_fastphi2.phiVENW2,
      lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2;
    rewrite ?blkH2_eq; exact eq_refl.
Qed.
Definition phiOptW2 (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH2 Fm s) else None
  | None => None
  end.
Lemma phiOptW2_eq d : phiOptW2 d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW2 phiOpt]. rewrite lin3s10_phi.phiFNC_eq, phiFNH2_eq. reflexivity. Qed.
Definition mkvW2 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeW Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW2 dec) P (lin3s9_uo.memOKQ P Dg).
Lemma mkvW2_eq n L0 Dg T R' : mkvW2 n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW2, mkv. rewrite phiOptW2_eq. reflexivity. Qed.
Definition mklmvSW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvSW2_eq c : mklmvSW2 c = mklmvS c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW2, mklmvS. dmw ltac:(rewrite ?mkvW2_eq). Qed.
End lin3c7_h2.

Module lin3c7_place.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_fast lin3e9_unit lin3s10_lm lin3s11_tape lin3s14_ltape lin3s17_cross
 lin3s17_fast lin3s17_place lin3s18_place.
Definition canonArrSW (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match lin3e47_fast.mklmvSW c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if (tail_eqb (vT v) t1 && list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s)))%bool
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrSW_eq x : canonArrSW x = canonArrS x.
Proof. destruct x as [[c Z] ZL]. unfold canonArrSW, canonArrS. rewrite lin3e47_fast.mklmvSW_eq. reflexivity. Qed.
Definition cellsFNW (Fm : fam) (s : N) : nat :=
  (rl (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm s))) + tlen (snd (lin3e1b_fastphi2.phiFNW2 Fm s)))%nat.
Lemma cellsFNW_eq Fm s : cellsFNW Fm s = cellsFN Fm s.
Proof. unfold cellsFNW, cellsFN. rewrite lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Definition bOfW (q : nat) (s : N) : N :=
  (3 * s + N.of_nat (cellsFNW (FO q t1) (s - s)) - N.of_nat (cellsFNW (FO q t1) s) + N.of_nat (lin3c1_cfdesc.usedEndF4 q t1) + N.of_nat (cQ q))%N.
Lemma bOfW_eq q s : bOfW q s = bOfF q s.
Proof. rewrite bOfF_eq. unfold bOfW, bOf, usedFN. rewrite !cellsFNW_eq, lin3c1_cfdesc.usedEndF4_eq. reflexivity. Qed.
Definition placeBW (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOfW (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOfW (S P) s) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Lemma placeBW_eq P s G : placeBW P s G = placeBf P s G.
Proof. unfold placeBW, placeBf. rewrite bOfW_eq. reflexivity. Qed.
Definition placeMoveSW (x : lscfg) : option (lscfg * nat) :=
  match canonArrSW x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (placeMin <=? P))%nat%bool then
      match placeBW P s G with
      | Some g => Some (placeOutS P s n g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveSW_eq x : placeMoveSW x = placeMoveS x.
Proof.
  unfold placeMoveSW, placeMoveS, placeMoveSP. rewrite canonArrSW_eq.
  destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|]; [|reflexivity]. destruct q as [|P]; [reflexivity|].
  rewrite placeBW_eq. reflexivity.
Qed.
Theorem placeMoveSW_sound x y k : placeMoveSW x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. rewrite placeMoveSW_eq. apply placeMoveS_sound. Qed.
End lin3c7_place.

Module lin3e44_reach.
Lemma zeros_blank k : [S0]^^k *> 0inf = 0inf.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [lpow app Str_app]. rewrite IH. symmetry. apply const_unfold.
Qed.
End lin3e44_reach.

Module lin3z04_fdh.
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_ltape lin3s14_lmove lin3e0_sim7 lin3s10_lm lin3s14_rfdesc lin3t_round lin3k_phi
 lin3b2_fast lin3s13_fdacc lin3e47_frame lin3s14_ffast lin3s14_fdesc lin3e47_fast lin3c7_h2.
Local Open Scope nat_scope.
Ltac dmw rw := repeat first [progress rw | match goal with |- context [match ?x with _ => _ end] => destruct x end]; reflexivity.
Definition mklmvW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvW2_eq c : mklmvW2 c = mklmv c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvW2, mklmv. dmw ltac:(rewrite ?mkvW2_eq). Qed.
End lin3z04_fdh.

Module lin3z04_vdsum.
Import lin3b1_jump lin3b2_rle lin3s3_ret lin3c4_cvd.
Local Open Scope N_scope.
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
Import lin3s10_lm lin3s14_ltape lin3s13_fdacc lin3s14_fdesc lin3s14_ffast.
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
End lin3z04_vdsum.

Module lin3z09_h2.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_junc
 lin3s21_fold lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s17_sim lin3s18_vdesc
 lin3r_rules lin3b2_walk lin3b2_shift lin3s11_chain lin3r_round lin3t_round lin3k_phi lin3b2_fast lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret
 lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left lin3s22_ident lin3s13_fdacc lin3e44_reach lin3e46_kern
 lin3e47_chain lin3e47_frame lin3s14_ffast lin3s14_fdesc lin3s11_train lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk
 lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
Set Warnings "-abstract-large-number".
Import lin3e47_fast lin3c6_eng lin3z09_blkw lin3z09_reg.
Definition phiONH2 (P : nat) (s : N) : list nat := phiOY P s.
Lemma phiONH2_u P s : phiONH2 P s =
  if (s =? 0)%N then (2 :: 2 :: dg (blkY P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkY P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkY P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Proof. unfold phiONH2. rewrite phiOY_ok, !blkY_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition phiVO_hwNH2 (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkY P (lin3e0_fastphi.LpF P - 1))
  else if (s <=? lin3e0_fastphi.LpF P)%N then ([1%nat], blkY P (s - 1)) else ([0%nat], blkY P (s - lin3e0_fastphi.LpF P - 1)).
Definition phiFNH2 (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dgE P s [0])%nat, T)
  | FO P T => (phiONH2 P s, T)
  | FVE P => (vbody [] (blkY P s), vtail (blkY P s))
  | FVO P => (vbody (fst (phiVO_hwNH2 P s)) (snd (phiVO_hwNH2 P s)), vtail (snd (phiVO_hwNH2 P s)))
  end.
Theorem phiFNH2_eq Fm s : phiFNH2 Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH2 lin3e1b_fastphi2.phiFNW2];
    rewrite ?dgE_eq, <- ?blkY_eq, ?phiONH2_u; unfold phiVO_hwNH2, lin3e1b_fastphi2.phiENW2, lin3e1b_fastphi2.phiONW2, lin3e1b_fastphi2.phiVENW2,
      lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2;
    rewrite ?blkY_W2; exact eq_refl.
Qed.

Definition phiOptW2 (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH2 Fm s) else None
  | None => None
  end.
Lemma phiOptW2_eq d : phiOptW2 d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW2 phiOpt]. rewrite lin3s10_phi.phiFNC_eq, phiFNH2_eq. reflexivity. Qed.
Definition mkvW2 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeY Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW2 dec) P (memY P Dg).
Lemma mkvW2_eq n L0 Dg T R' : mkvW2 n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW2, mkv. rewrite phiOptW2_eq, decodeY_eq, memY_eq. reflexivity. Qed.
Definition mklmvSW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parseRY RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (regR Dg T) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvSW2_eq c : mklmvSW2 c = mklmvS c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW2, mklmvS. rewrite parseRY_eq. dmw ltac:(rewrite ?mkvW2_eq, ?regR_eq). Qed.
Definition liftSLvW2 (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Lemma liftSLvW2_eq g g' x : (forall v sc, g' v sc = g v sc) -> liftSLvW2 g' x = liftSLv g x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftSLvW2, liftSLv. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvS _) as [v|]; [|exact eq_refl]. rewrite H. exact eq_refl.
Qed.
Definition liftLRW2 (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Lemma liftLRW2_eq g g' guard x : (forall v c, g' v c = g v c) -> liftLRW2 g' guard x = lin3s15_lift.liftLR g guard x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW2, lin3s15_lift.liftLR. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite H. reflexivity.
Qed.

Definition anaEH2 (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s <? LP)%N then
    let W := blkY P s in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, true, s, sD W, b) else None
  else None.
Definition anaSH2 (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s =? 0)%N then None else
  let xm := (s <=? LP)%N in
  let rho := if xm then (s - 1)%N else (s - LP - 1)%N in
  if (rho <? LP)%N then
    let W := blkY P rho in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, xm, rho, sD W, b) else None
  else None.
Definition anaCH2 (F : fam) (s : N) : option lin3s7_child.fstate :=
  match F with FO P tE => anaSH2 P s | FE P tE => anaEH2 P s | _ => None end.
Lemma anaCH2_eq F s : anaCH2 F s = lin3s8_chain.anaC F s.
Proof.
  destruct F as [P []|P []|P|P]; try exact eq_refl; cbn [anaCH2 lin3s8_chain.anaC].
  - unfold anaEH2, lin3s8_chain.anaE. cbv zeta. rewrite !blkY_W2. exact eq_refl.
  - unfold anaSH2, lin3s7_child.anaS. cbv zeta. rewrite !blkY_W2. exact eq_refl.
Qed.
End lin3z09_h2.

Module lin3z09_kern.
(* the jump searches of level four with the number of cells computed without the word (lin3z09_blkw.cellY).  Every function is proven equal to the one it replaces:
     cellF Fm s        = cells of phiFNH2 Fm s
     jumpHint2Y        = lin3s5_child.jumpHint2        (child)
     bsearchY, jumpKY  = lin3m3_child bsearchW, jumpKW (the child's head) *)
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast
 lin3e0_sim7 lin3e1b_sim9 lin3s2_train lin3m3_child lin3s5_child lin3s7_blk lin3s7_cells lin3z09_word lin3z09_blkw lin3z09_h2 List Arith NArith ZArith
 Bool ListNotations.
Lemma cellsD_mid A w : N.of_nat (cellsD (A ++ dg w ++ [0])%nat) = (N.of_nat (cellsD A) + 6 * N.of_nat (length w) + cellsW w + 3)%N.
Proof. rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg. cbn [cellsD]. lia. Qed.
Local Open Scope N_scope.
Definition cellsO (P : nat) (s : N) : N := cellO P s.
Lemma cellsO_eq P s : cellsO P s = N.of_nat (cellsD (phiONH2 P s)).
Proof.
  unfold cellsO. rewrite cellO_ok, phiONH2_u. unfold cellOs. cbv zeta.
  destruct (s =? 0); [|destruct (s <=? lin3e0_fastphi.LpF P)]; rewrite cellY_eq, blkY_eq;
    match goal with |- _ = N.of_nat (cellsD (2 :: ?d :: dg ?w ++ [0])%nat) =>
      change (2 :: d :: dg w ++ [0])%nat with ([2; d] ++ dg w ++ [0])%nat; rewrite (cellsD_mid [2; d]%nat w), blkN_length end; cbn [cellsD]; lia.
Qed.
Definition cellF (Fm : fam) (s : N) : N :=
  match Fm with
  | FE P T => 8 + 6 * ofn P + cellY P s + N.of_nat (tlen T)
  | FO P T => cellsO P s + N.of_nat (tlen T)
  | _ => N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 Fm s))
  end.
Lemma cellF_eq Fm s : cellF Fm s = N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 Fm s)).
Proof.
  destruct Fm as [P T|P T|P|P]; try reflexivity; unfold cellF, lin3s5_absorb.cellsQ; cbn [phiFNH2 fst snd]; rewrite Nat2N.inj_add.
  all: first [rewrite cellsO_eq; reflexivity|idtac].
  all: rewrite ofn_eq, cellY_eq, dgE_eq; change (2 :: dg (blkN P s) ++ [0])%nat with ([2] ++ dg (blkN P s) ++ [0])%nat;
    rewrite (cellsD_mid [2]%nat), blkN_length; cbn [cellsD]; lia.
Qed.

(* ---------- chain / absorb ---------- *)
Definition uY (Fm : fam) (s k c0 : N) : N := 3 * k + cellF Fm (s - k) - c0.
Lemma uY_P Fm s k c0 : uY Fm s k (N.of_nat c0) = lin3s5_absorb.usedP Fm s k c0.
Proof. unfold uY, lin3s5_absorb.usedP. rewrite cellF_eq, lin3s5_absorb.cellsQ_eq, phiFNH2_eq. reflexivity. Qed.
Definition usedWQY (Fm : fam) (s k : N) : N := uY Fm s k (cellF Fm s).
Lemma usedWQY_eq Fm s k : usedWQY Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. unfold usedWQY, uY, lin3s5_vdesc.usedWQ. rewrite !cellF_eq, !phiFNH2_eq. reflexivity. Qed.

(* ---------- child ---------- *)
Lemma phiOY_eq P s : phiONH2 P s = phiOW P s.
Proof. rewrite phiONH2_u, !blkY_W2. exact eq_refl. Qed.
Definition uO (c0 : N) (P : nat) (s k : N) : N := 3 * k + cellsO P (s - k) - c0.
Lemma uO_eq c0 P s k : uO (N.of_nat c0) P s k = usedD c0 k (phiOW P (s - k)).
Proof. unfold uO, usedD. rewrite cellsO_eq, phiOY_eq. reflexivity. Qed.
Fixpoint kdownY (fuel : nat) (P : nat) (s G c0 k : N) : option N :=
  match fuel with
  | O => None
  | S f => let u := uO c0 P s k in if u <=? G then Some k else if k =? 0 then None else kdownY f P s G c0 (k - ((u - G) / 3 + 1))
  end.
Definition wk (P : nat) (s k : N) : N * list nat := (k, phiONH2 P (s - k)).
Lemma kdownY_eq fuel P s G c0 : forall k, option_map (wk P s) (kdownY fuel P s G (N.of_nat c0) k) = kdown fuel P s G c0 k.
Proof.
  induction fuel as [|f IH]; intro k; [reflexivity|]. cbn [kdownY kdown]. cbv zeta. rewrite uO_eq.
  destruct (_ <=? G); [cbn [option_map]; unfold wk; rewrite phiOY_eq; reflexivity|]. destruct (k =? 0); [reflexivity|apply IH].
Qed.
Fixpoint kupY (fuel : nat) (P : nat) (s G c0 k : N) : N :=
  match fuel with
  | O => k
  | S f => if s <=? k then k else if uO c0 P s (k + 1) <=? G then kupY f P s G c0 (k + 1) else k
  end.
Lemma kupY_eq fuel P s G c0 : forall k, wk P s (kupY fuel P s G (N.of_nat c0) k) = kup fuel P s G c0 k (phiONH2 P (s - k)).
Proof.
  induction fuel as [|f IH]; intro k; [reflexivity|]. cbn [kupY kup]. cbv zeta. rewrite uO_eq.
  destruct (s <=? k); [reflexivity|]. rewrite <- phiOY_eq. destruct (_ <=? G); [apply IH|reflexivity].
Qed.
Definition jumpHint2Y (fu : nat) (P : nat) (s G c0 : N) (dh : Z) : option (N * list nat) :=
  let k := Z.to_N ((Z.of_N G - 2 - dh) / 3) in
  let slow := fun _ : unit => match kdownY fu P s G c0 (N.min s ((G + c0) / 3)) with Some k0 => Some (wk P s (kupY fu P s G c0 k0)) | None => None end in
  if k <=? s then if uO c0 P s k + 2 =? G then Some (wk P s k) else slow tt else slow tt.
Lemma jumpHint2Y_eq fu P s G c0 dh : jumpHint2Y fu P s G (N.of_nat c0) dh = jumpHint2 fu P s G c0 dh.
Proof.
  unfold jumpHint2Y, jumpHint2, guessJ. cbv zeta. rewrite uO_eq.
  assert (E : match kdownY fu P s G (N.of_nat c0) (N.min s ((G + N.of_nat c0) / 3)) with
              | Some k0 => Some (wk P s (kupY fu P s G (N.of_nat c0) k0)) | None => None end = jumpHint fu P s G c0).
  { unfold jumpHint. rewrite <- kdownY_eq. destruct (kdownY _ _ _ _ _ _) as [k0|]; [|reflexivity].
    cbn [option_map]. unfold wk at 2. rewrite kupY_eq. reflexivity. }
  destruct (_ <=? s); [|exact E]. destruct (_ =? G); [unfold wk; rewrite phiOY_eq; reflexivity|exact E].
Qed.
Fixpoint bsearchY (fuel : nat) (F : fam) (s G c0 lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if hi <=? lo then lo else
    let mid := N.div2 (lo + hi + 1) in
    if uY F s mid c0 <=? G then bsearchY f F s G c0 mid hi else bsearchY f F s G c0 lo (mid - 1)
  end.
Lemma bsearchY_eq F s G : forall fuel lo hi, bsearchY fuel F s G (cellF F s) lo hi = bsearchW fuel F s G lo hi.
Proof.
  induction fuel as [|f IH]; intros lo hi; [reflexivity|]. cbn [bsearchY bsearchW]. cbv zeta. rewrite N.div2_div.
  change (uY F s ((lo + hi + 1) / 2) (cellF F s)) with (usedWQY F s ((lo + hi + 1) / 2)). rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, !IH. reflexivity.
Qed.
Definition jumpKY (F : fam) (s G : N) : N :=
  let c0 := cellF F s in
  let hi := N.min s ((G + c0) / 3) in
  let lo := hi - (2 * c0 + 8) in
  if uY F s lo c0 <=? G then bsearchY (2 * N.to_nat (N.size (hi - lo)) + 4) F s G c0 lo hi
  else bsearchY (2 * N.to_nat (N.size s) + 4) F s G c0 0 s.
Lemma jumpKY_eq F s G : jumpKY F s G = jumpKW F s G.
Proof.
  unfold jumpKY, jumpKW. cbv zeta. rewrite !bsearchY_eq.
  match goal with |- context [uY F s ?l (cellF F s)] => change (uY F s l (cellF F s)) with (usedWQY F s l) end.
  rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, cellF_eq, lin3s5_absorb.cellsQ_eq, phiFNH2_eq. reflexivity.
Qed.
End lin3z09_kern.

Module lin3z09_fold.
(* the fold of the regular trains (lin3s21_fold.foldL) with a marker test that stops at the first wrong bit.   6 LpN q = 2^(2q+3) - 2 is the binary word 1..10 with 2q+2 ones:
     isLpY = lin3s21_fold.isLp,   hasTY = hasT,   foldRY = foldR,   foldLY = foldL,   foY = lin3e47_frame.fo *)
(* all ones, 2q+2 of them *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc lin3s21_fold.
Fixpoint ones2 (p : positive) (q : nat) : option nat :=
  match p with
  | xI xH => Some q
  | xI (xI p') => ones2 p' (S q)
  | _ => None
  end.
Definition isLpY (g : N) : option nat := match g with Npos (xO p) => ones2 p 0 | _ => None end.
Lemma ones2_spec : forall p q r, ones2 p q = Some r -> (q <= r)%nat /\ (Npos p + 1 = 4 ^ N.of_nat (S (r - q)))%N.
Proof.
  fix IH 1. intros [[p|p|]|p|] q r H; cbn [ones2] in H; try discriminate H.
  - destruct (IH p (S q) r H) as [L E]. split; [lia|].
    replace (S (r - q)) with (S (S (r - S q))) by lia. rewrite Nat2N.inj_succ, N.pow_succ_r', <- E. lia.
  - injection H as ->. split; [lia|]. rewrite Nat.sub_diag. reflexivity.
Qed.
Lemma ones2_pow : forall r q p, (Npos p + 1 = 4 ^ N.of_nat (S r))%N -> ones2 p q = Some (q + r)%nat.
Proof.
  induction r as [|r IH]; intros q p H.
  - assert (p = 3%positive) as -> by (change (4 ^ N.of_nat 1)%N with 4%N in H; lia). cbn [ones2]. rewrite Nat.add_0_r. reflexivity.
  - rewrite Nat2N.inj_succ, N.pow_succ_r' in H.
    assert (B : (4 <= 4 ^ N.of_nat (S r))%N) by (rewrite Nat2N.inj_succ, N.pow_succ_r'; pose proof (N.pow_nonzero 4 (N.of_nat r)); lia).
    destruct p as [[p|p|]|p|]; try lia. cbn [ones2]. rewrite (IH (S q) p) by lia. f_equal. lia.
Qed.
Lemma isLp_c q : isLp (6 * LpN q) = Some q.
Proof.
  unfold isLp. pose proof (gap_pow q) as G.
  assert (E2 : (6 * LpN q + 2 = 2 ^ N.of_nat (2 * q + 3))%N) by lia.
  rewrite E2, N.log2_pow2 by lia. rewrite N.shiftl_1_l, N.eqb_refl.
  replace (N.of_nat (2 * q + 3)) with (2 * N.of_nat (S q) + 1)%N by lia.
  assert (O : N.odd (2 * N.of_nat (S q) + 1) = true) by (apply N.odd_spec; exists (N.of_nat (S q)); reflexivity). rewrite O.
  replace (3 <=? 2 * N.of_nat (S q) + 1)%N with true by (symmetry; apply N.leb_le; lia). cbn [andb].
  replace (2 * N.of_nat (S q) + 1 - 3)%N with (2 * N.of_nat q)%N by lia. rewrite N.div2_double, Nat2N.id. reflexivity.
Qed.
Lemma pow4_2 q : (4 ^ N.of_nat (S q) * 2 = 2 ^ N.of_nat (2 * q + 3))%N.
Proof. change 4%N with (2 ^ 2)%N. rewrite <- N.pow_mul_r. replace (N.of_nat (2 * q + 3)) with (N.succ (2 * N.of_nat (S q))) by lia. rewrite N.pow_succ_r'. lia. Qed.
Lemma isLpY_eq g : isLpY g = isLp g.
Proof.
  destruct (isLp g) as [q|] eqn:E.
  - apply isLp_spec in E. subst g. pose proof (gap_pow q) as G. pose proof (pow4_2 q) as P.
    assert (H : (6 * LpN q + 2 = 4 ^ N.of_nat (S q) * 2)%N) by lia.
    assert (B : (4 <= 4 ^ N.of_nat (S q))%N) by (rewrite Nat2N.inj_succ, N.pow_succ_r'; pose proof (N.pow_nonzero 4 (N.of_nat q)); lia).
    destruct (6 * LpN q)%N as [|[p|p|]]; cbn [isLpY]; try (exfalso; lia). rewrite (ones2_pow q 0 p) by lia. reflexivity.
  - destruct (isLpY g) as [q|] eqn:F; [|reflexivity]. exfalso.
    destruct g as [|[p|p|]]; try discriminate F. cbn [isLpY] in F. apply ones2_spec in F. destruct F as [_ F]. rewrite Nat.sub_0_r in F.
    pose proof (gap_pow q) as G. pose proof (pow4_2 q) as P. assert (N.pos (xO p) = 6 * LpN q)%N as X by lia. rewrite X, isLp_c in E. discriminate E.
Qed.
Definition consMY (thr : nat) (g : N) (Z : list titem) : list titem :=
  match isLpY g with
  | Some q =>
    match Z with
    | TReg p M :: Z' => if Nat.eqb q (S p) then TReg q (S M) :: Z' else TReg q 1 :: finT thr Z
    | _ => TReg q 1 :: Z
    end
  | None => TRun (S0, g) :: TRun (S1, 6%N) :: finT thr Z
  end.
Lemma consMY_eq thr g Z : consMY thr g Z = consM thr g Z.
Proof. unfold consMY, consM. rewrite isLpY_eq. reflexivity. Qed.
Fixpoint foldRY (thr : nat) (X : list run) (Z : list titem) {struct X} : list titem :=
  match X with
  | [] => Z
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then consMY thr g (foldRY thr X2 Z) else TRun r :: finT thr (foldRY thr X1 Z)
    | _, _ => TRun r :: finT thr (foldRY thr X1 Z)
    end
  end.
Lemma foldRY_len thr Z : forall n X, (length X <= n)%nat -> foldRY thr X Z = foldR thr X Z.
Proof.
  induction n as [|n IH]; intros X L; [destruct X; [reflexivity|cbn in L; lia]|].
  destruct X as [|[[|] g] [|[[|] m] X2]]; try reflexivity; cbn [length] in L.
  - change (TRun (S0, g) :: finT thr (foldRY thr ((S0, m) :: X2) Z) = TRun (S0, g) :: finT thr (foldR thr ((S0, m) :: X2) Z)). rewrite IH by (cbn [length]; lia). reflexivity.
  - change ((if (m =? 6)%N then consMY thr g (foldRY thr X2 Z) else TRun (S0, g) :: finT thr (foldRY thr ((S1, m) :: X2) Z)) =
            (if (m =? 6)%N then consM thr g (foldR thr X2 Z) else TRun (S0, g) :: finT thr (foldR thr ((S1, m) :: X2) Z))).
    rewrite consMY_eq, !IH by (cbn [length]; lia). reflexivity.
  - change (TRun (S1, g) :: finT thr (foldRY thr ((S0, m) :: X2) Z) = TRun (S1, g) :: finT thr (foldR thr ((S0, m) :: X2) Z)). rewrite IH by (cbn [length]; lia). reflexivity.
  - change (TRun (S1, g) :: finT thr (foldRY thr ((S1, m) :: X2) Z) = TRun (S1, g) :: finT thr (foldR thr ((S1, m) :: X2) Z)). rewrite IH by (cbn [length]; lia). reflexivity.
Qed.
Lemma foldRY_eq thr Z X : foldRY thr X Z = foldR thr X Z.
Proof. exact (foldRY_len thr Z (length X) X (le_n _)). Qed.
Definition stepT (prev g : N) (len : nat) : nat :=
  if Nat.ltb 0 len then
    match prev with
    | Npos (xO (xI r)) => if (match g with N0 => 1 | Npos p => Npos (Pos.succ p) end =? Npos r)%N then
                            if (N.log2 prev =? N.log2 g + 2)%N then S len else 1%nat else 1%nat
    | _ => 1%nat
    end
  else 1%nat.
Lemma stepT_eq prev g len : stepT prev g len =
  if (Nat.ltb 0 len && (N.log2 prev =? N.log2 g + 2)%N && (4 * g + 6 =? prev)%N)%bool then S len else 1%nat.
Proof.
  unfold stepT. destruct (Nat.ltb 0 len); [|reflexivity]. cbn [andb].
  destruct (4 * g + 6 =? prev)%N eqn:E.
  - apply N.eqb_eq in E. rewrite andb_true_r. subst prev. destruct g as [|g]; [reflexivity|].
    replace (4 * N.pos g + 6)%N with (Npos (xO (xI (Pos.succ g)))) by lia. rewrite N.eqb_refl. reflexivity.
  - rewrite andb_false_r. destruct prev as [|[p|[r|[r|r|]|]|]]; try reflexivity.
    + destruct (_ =? N.pos r)%N eqn:F; [|reflexivity]. apply N.eqb_eq in F. apply N.eqb_neq in E. exfalso. apply E. destruct g; lia.
Qed.
Fixpoint hasTY (thr : nat) (prev : N) (len : nat) (X : list run) {struct X} : bool :=
  match X with
  | [] => false
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then
        let len' := stepT prev g len in
        if (if Nat.leb thr len' then isSomeN (isLpY g) else false) then true else hasTY thr g len' X2
      else hasTY thr 0 0 X1
    | _, _ => hasTY thr 0 0 X1
    end
  end.
Lemma hasTY_len thr : forall n X prev len, (length X <= n)%nat -> hasTY thr prev len X = hasT thr prev len X.
Proof.
  induction n as [|n IH]; intros X prev len L; [destruct X; [reflexivity|cbn in L; lia]|].
  destruct X as [|[[|] g] [|[[|] m] X2]]; try reflexivity; cbn [length] in L.
  - change (hasTY thr 0 0 ((S0, m) :: X2) = hasT thr 0 0 ((S0, m) :: X2)). apply IH. cbn [length]. lia.
  - change ((if (m =? 6)%N then if (if Nat.leb thr (stepT prev g len) then isSomeN (isLpY g) else false) then true else hasTY thr g (stepT prev g len) X2
             else hasTY thr 0 0 ((S1, m) :: X2)) =
            (if (m =? 6)%N then
               let len' := if (Nat.ltb 0 len && (N.log2 prev =? N.log2 g + 2)%N && (4 * g + 6 =? prev)%N)%bool then S len else 1%nat in
               if (Nat.leb thr len' && isSomeN (isLp g))%bool then true else hasT thr g len' X2
             else hasT thr 0 0 ((S1, m) :: X2))).
    cbv zeta. rewrite <- stepT_eq, isLpY_eq, !IH by (cbn [length]; lia). destruct (Nat.leb thr (stepT prev g len)); reflexivity.
  - change (hasTY thr 0 0 ((S0, m) :: X2) = hasT thr 0 0 ((S0, m) :: X2)). apply IH. cbn [length]. lia.
  - change (hasTY thr 0 0 ((S1, m) :: X2) = hasT thr 0 0 ((S1, m) :: X2)). apply IH. cbn [length]. lia.
Qed.
Lemma hasTY_eq thr X prev len : hasTY thr prev len X = hasT thr prev len X.
Proof. exact (hasTY_len thr (length X) X prev len (le_n _)). Qed.
Definition foldCY (thr : nat) (sc : scfg) : scfg :=
  let '((q, LL, s, RR), Z) := sc in
  if hasTY thr 0 0 RR then
    let '(R', Z') := splitRuns (finT thr (foldRY thr RR Z)) in ((q, LL, s, R'), Z')
  else sc.
Definition foldLY (thr : nat) (x : lscfg) : lscfg := let '(sc, ZL) := x in (foldCY thr sc, ZL).
Lemma foldLY_eq thr x : foldLY thr x = foldL thr x.
Proof. destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold foldLY, foldL, foldCY, foldC. rewrite hasTY_eq, foldRY_eq. reflexivity. Qed.
Definition foY (m : lsmac) : lsmac := fun x => match m x with Some (y, k) => Some (foldLY foldMin y, k) | None => None end.
Lemma foY_sound m : LSound m -> LSound (foY m).
Proof.
  intros H x y k E. apply (lin3e47_frame.fo_sound m H x y k). rewrite <- E. unfold foY, lin3e47_frame.fo. destruct (m x) as [[z j]|]; [|reflexivity]. rewrite foldLY_eq. reflexivity.
Qed.
End lin3z09_fold.
