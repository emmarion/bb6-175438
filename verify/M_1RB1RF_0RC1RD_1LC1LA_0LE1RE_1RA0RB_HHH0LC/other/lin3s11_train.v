From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_child lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s11_tape.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition SzN (p k : nat) : N := 2 * 4 ^ N.of_nat (S p) * ((16 ^ N.of_nat (S k) - 1) / 15).
Lemma pow_ge1 a n : 1 <= a -> 1 <= a ^ n.
Proof. intro H. induction n as [|n IH] using N.peano_ind; [rewrite N.pow_0_r; lia|]. rewrite N.pow_succ_r'. nia. Qed.
Lemma SzN_eq p k : Z.of_N (SzN p k) = SzC p k.
Proof.
  unfold SzN, SzC, pw. pose proof (pow_ge1 16 (N.of_nat (S k)) ltac:(lia)) as H16.
  rewrite !N2Z.inj_mul, N2Z.inj_div, N2Z.inj_sub, !N2Z.inj_pow by lia. rewrite !nat_N_Z. reflexivity.
Qed.
Lemma uz_sign T0 b p0 k : (0 <=? UzC (Z.of_N (T0 + bD b)) p0 k)%Z = (SzN (p0 - k) k <=? 4 ^ N.of_nat k * (T0 + bD b)).
Proof.
  unfold UzC. rewrite <- SzN_eq.
  replace (pw k * Z.of_N (T0 + bD b))%Z with (Z.of_N (4 ^ N.of_nat k * (T0 + bD b))).
  2:{ unfold pw. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  destruct (N.leb_spec (SzN (p0 - k) k) (4 ^ N.of_nat k * (T0 + bD b))) as [H|H].
  - apply Z.leb_le. lia.
  - apply Z.leb_gt. lia.
Qed.
Definition trainChkN (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := D + 2 - bD b in
  let J := Jw P M in
  (Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0) &&
   (SzN (p0 - (M - 1)) (M - 1) <=? 4 ^ N.of_nat (M - 1) * (T0 + bD b)) &&
   forallb (fun k => winAny (P + k) (P + k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) &&
   (if Nat.leb M J then true else
      winAny P (P + M) Dlo 0 && forallb (fun p => winAny P (P + M) Dlo (Z.to_N (vwin p J)))
                                    (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))))%bool.
Theorem trainChkN_eq P T0 D b p0 M : trainChkN P T0 D b p0 M = trainChk P T0 D b p0 M.
Proof. unfold trainChkN, trainChk. rewrite uz_sign. reflexivity. Qed.
Definition tSubN (p0 m : nat) : N := 2 * 4 ^ N.of_nat (p0 + 3 - m) * ((16 ^ N.of_nat m - 1) / 15).
Lemma tSubN_eq p0 m : Z.of_N (tSubN p0 m) = tSubC p0 m.
Proof.
  unfold tSubN, tSubC. pose proof (pow_ge1 16 (N.of_nat m) ltac:(lia)) as H16.
  rewrite !N2Z.inj_mul, N2Z.inj_div, N2Z.inj_sub, !N2Z.inj_pow by lia. rewrite !nat_N_Z. reflexivity.
Qed.
Definition regTN (P : nat) (rho D : N) (b : ps) (p0 m : nat) : N := 4 ^ N.of_nat m * (3 * rho - D + bD b) - tSubN p0 m.
Lemma Z2N_sub a b : Z.to_N (Z.of_N a - Z.of_N b) = a - b.
Proof.
  destruct (N.le_ge_cases b a) as [H|H].
  - rewrite <- N2Z.inj_sub by exact H. apply N2Z.id.
  - replace (a - b) with 0 by lia. destruct (Z.of_N a - Z.of_N b)%Z eqn:E; try reflexivity. lia.
Qed.
Lemma regTN_eq P rho D b p0 m : regTN P rho D b p0 m = Z.to_N (regT P rho D b p0 m).
Proof.
  unfold regTN, regT. rewrite <- tSubN_eq.
  replace (4 ^ Z.of_nat m * Z.of_N (3 * rho - D + bD b))%Z with (Z.of_N (4 ^ N.of_nat m * (3 * rho - D + bD b))).
  2:{ rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  symmetry. apply Z2N_sub.
Qed.
Lemma val4_digit ds : Forall (fun d => d < 4) ds -> forall j, (lin3e0_fastphi.val4 ds / 4 ^ N.of_nat j) mod 4 = nth j ds 0.
Proof.
  induction ds as [|d ds IH]; intros HF j.
  - cbn [lin3e0_fastphi.val4]. rewrite N.Div0.div_0_l. destruct j; reflexivity.
  - inversion HF as [|? ? Hd Hds]; subst. cbn [lin3e0_fastphi.val4]. destruct j as [|j].
    + cbn [nth]. change (4 ^ N.of_nat 0) with 1. rewrite N.div_1_r.
      replace (d + 4 * lin3e0_fastphi.val4 ds) with (d + lin3e0_fastphi.val4 ds * 4) by lia.
      rewrite N.Div0.mod_add. apply N.mod_small. exact Hd.
    + cbn [nth]. rewrite Nat2N.inj_succ, N.pow_succ_r', <- N.Div0.div_div.
      replace ((d + 4 * lin3e0_fastphi.val4 ds) / 4) with (lin3e0_fastphi.val4 ds).
      * apply IH, Hds.
      * replace (d + 4 * lin3e0_fastphi.val4 ds) with (d + lin3e0_fastphi.val4 ds * 4) by lia.
        rewrite N.div_add by lia. rewrite N.div_small by exact Hd. lia.
Qed.
Definition dlo (d : N) : N := dlt (pairOf d).
Fixpoint sumN0 (l : list N) (h : nat) : N := match h with O => 0 | S h' => dlo (nth h' l 0) + sumN0 l h' end.
Fixpoint sumLo (l : list N) (h : nat) (acc : N) {struct h} : N :=
  match h with
  | O => acc
  | S h' => match l with [] => acc + 3 * N.of_nat h | d :: l' => sumLo l' h' (acc + dlo d) end
  end.
Lemma sumN0_cons d l h : sumN0 (d :: l) (S h) = dlo d + sumN0 l h.
Proof. induction h as [|h IH]; [cbn [sumN0 nth]; lia|]. cbn [sumN0 nth] in *. rewrite IH. lia. Qed.
Lemma sumN0_nil h : sumN0 [] h = 3 * N.of_nat h.
Proof.
  induction h as [|h IH]; [reflexivity|]. cbn [sumN0]. rewrite IH.
  replace (nth h (@nil N) 0) with 0 by (destruct h; reflexivity).
  replace (dlo 0) with 3 by reflexivity. rewrite Nat2N.inj_succ. lia.
Qed.
Lemma sumLo_eq h : forall l acc, sumLo l h acc = acc + sumN0 l h.
Proof.
  induction h as [|h IH]; intros l acc; [cbn [sumLo sumN0]; lia|].
  destruct l as [|d l]; cbn [sumLo].
  - rewrite sumN0_nil. reflexivity.
  - rewrite IH, sumN0_cons. lia.
Qed.
Lemma sD_lowW x h : sD (lowW x h) = sumN0 (tl (lin3e0_fastphi.digN x)) h.
Proof.
  destruct (lin3e0_fastphi.digN_spec x) as [Hv HF].
  induction h as [|h IH]; [reflexivity|]. cbn [lowW sD sumN0]. rewrite IH. f_equal.
  unfold dlo. f_equal. rewrite <- Hv at 1. rewrite val4_digit by exact HF.
  destruct (lin3e0_fastphi.digN x); destruct h; reflexivity.
Qed.
Definition sDT (P : nat) (T : N) : N := sumLo (tl (lin3e0_fastphi.digN (T / 4))) (Nat.pred P) 0.
Theorem sDT_eq P T : sDT P T = sD (wordT P T).
Proof. unfold sDT, wordT. rewrite sumLo_eq, sD_app, sD_lowW. cbn [sD dlt]. lia. Qed.
Definition regStateF (P : nat) (rho Dv : N) (b : ps) (p0 m : nat) : N * N :=
  let T' := regTN P rho Dv b p0 m in
  let Dv' := sDT (P + m) T' in
  ((T' + Dv') / 3, Dv').
Theorem regStateF_eq P rho Dv b p0 m : regStateF P rho Dv b p0 m = regState P rho Dv b p0 m.
Proof. unfold regStateF, regState. rewrite regTN_eq, sDT_eq. reflexivity. Qed.
Definition trainStep (F : fam) (f : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := f in
  if (isChainFam F && trainChkN (fsP F) (3 * rho - Dv) Dv b p0 k)%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv b p0 k in
    let F' := famSn k F in
    let LP' := lin3e0_fastphi.LpF (fsP F + k) in
    Some (gS2C p0 k + Dv - Dv' - bD b, F', vOf F' xm LP' rho', (LP', xm, rho', Dv', pDp))
  else None.
Theorem trainStep_chRun F s f p0 k h R'' inc F' s' f' : CInv F s (Some f) ->
  trainStep F f p0 k = Some (inc, F', s', f') -> 9 <= h ->
  (1 <= k <= p0)%nat /\
  chRun F s f (regRunsC p0 k ++ (S0, h) :: R'') k = Some (inc, F', s', f', pushn S0 h R'', regGaps p0 k).
Proof.
  destruct f as [[[[LP xm] rho] Dv] bb]. intros HC H Hh. unfold trainStep in H.
  destruct (isChainFam F && trainChkN (fsP F) (3 * rho - Dv) Dv bb p0 k)%bool eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [HF Ek]. rewrite trainChkN_eq in Ek.
  destruct (CInv_InvB _ _ _ _ _ _ _ HC) as (_ & HL & HI).
  destruct (trainChk_sound _ _ _ _ _ _ HI Ek) as (Hm & kk & rho' & Dv' & Hr).
  destruct (regState_ok (fsP F) rho Dv bb p0 k kk rho' Dv' HI ltac:(lia) ltac:(lia) Hr) as [ES Ekk].
  rewrite regStateF_eq, ES in H. injection H as <- <- <- <-.
  split; [exact Hm|].
  rewrite (chRun_reg k p0 F s _ _ LP xm rho Dv bb h R'' kk rho' Dv' eq_refl eq_refl HF Hm Hr Hh).
  rewrite HL, iter4_LpN, lin3e0_fastphi.LpF_eq, Ekk. reflexivity.
Qed.
Lemma regRuns_C p m : regRuns p m = regRunsC p m.
Proof. revert p. induction m as [|m IH]; intro p; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma LpN_pos' p : 1 <= LpN p.
Proof. induction p as [|p IH]; cbn [LpN]; lia. Qed.
Theorem trainStep_items p0 M k Z : (1 <= k)%nat -> (k < M)%nat -> (k < p0)%nat ->
  9 <= 6 * LpN (p0 - k) /\
  matI (TReg p0 M :: Z) = regRunsC p0 k ++ (S0, 6 * LpN (p0 - k)) :: ((S1, 6) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) /\
  pushn S0 (6 * LpN (p0 - k)) ((S1, 6) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) = matI (TReg (p0 - k) (M - k) :: Z).
Proof.
  intros H1 H2 H3. split.
  - destruct (p0 - k)%nat as [|q] eqn:E; [lia|]. pose proof (LpN_pos' q). cbn [LpN]. lia.
  - split.
    + cbn [matI]. replace M with (k + (S (M - k - 1)))%nat at 1 by lia.
      rewrite regRuns_add, <- app_assoc, regRuns_C. reflexivity.
    + replace (M - k)%nat with (S (M - k - 1)) by lia. cbn [matI regRuns app].
      pose proof (LpN_pos' (p0 - k)). unfold pushn. destruct (6 * LpN (p0 - k)) eqn:E6; [lia|].
      replace (S (M - k - 1) - 1)%nat with (M - k - 1)%nat by lia. reflexivity.
Qed.
