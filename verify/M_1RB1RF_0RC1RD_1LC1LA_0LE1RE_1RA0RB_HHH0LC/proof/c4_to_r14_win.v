From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_s3_walk c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi r_to_t_count.
From L3 Require lin3r13_tlaw.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3r14_win.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s7_child lin3s8_bor lin3r13_tlaw.
Lemma pow4_pos (a : nat) : 4 ^ N.of_nat a <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Lemma digit_mod T (a b : nat) : (a < b)%nat ->
  ((T mod 4 ^ N.of_nat b) / 4 ^ N.of_nat a) mod 4 = (T / 4 ^ N.of_nat a) mod 4.
Proof.
  intro Hab.
  replace (4 ^ N.of_nat b) with (4 ^ N.of_nat a * (4 * 4 ^ N.of_nat (b - S a)))
    by (rewrite <- pow4_S, <- N.pow_add_r; f_equal; lia).
  rewrite N.Div0.mod_mul_r.
  pose proof (N.mod_lt T (4 ^ N.of_nat a) (pow4_pos a)) as Hlt.
  rewrite N.mul_comm, N.div_add by apply pow4_pos.
  rewrite N.div_small by exact Hlt. rewrite N.add_0_l.
  rewrite N.Div0.mod_mul_r. rewrite N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma lowW_mod T h : forall b, (h < b)%nat -> lowW (T mod 4 ^ N.of_nat b) h = lowW T h.
Proof.
  induction h as [|h IH]; intros b Hb; [reflexivity|]. rewrite !lowW_S. rewrite digit_mod by lia.
  rewrite IH by lia. reflexivity.
Qed.
Definition winOK (u : N) (j : nat) : bool :=
  negb ((u / 4 ^ N.of_nat j) mod 4 =? 3) && okb (lowW u j).
Lemma winOK_mod u j b : (j < b)%nat -> winOK (u mod 4 ^ N.of_nat b) j = winOK u j.
Proof. intro H. unfold winOK. rewrite digit_mod, lowW_mod by lia. reflexivity. Qed.
Lemma cntB_le w : cntB w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntB length]; lia. Qed.
Lemma cntC_le w : cntC w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntC length]; lia. Qed.
Lemma sD_NF_bnd w : NF w -> 2 * N.of_nat (length w) <= sD w <= 4 * N.of_nat (length w).
Proof. intro H. pose proof (sD_count w H). pose proof (cntB_le w). pose proof (cntC_le w). lia. Qed.
Theorem fs8_some P rho D b p : (1 <= p)%nat -> InvB P rho D b -> 2 * 4 ^ N.of_nat (S p) <= 3 * rho - D ->
  (forall W', NF W' -> length W' = P -> Tv W' + 2 * 4 ^ N.of_nat (S p) = 3 * rho - D + bD b ->
     critb8 (Tv W') (sD W') = true) ->
  exists r, fastStep8 P rho D b (6 * LpN p) = Some r.
Proof.
  intros Hp HI HT Hcr. pose proof (gap_complete p Hp) as Eg.
  unfold fastStep8. rewrite Eg.
  destruct (N.shiftr _ _) as [|x] eqn:Et.
  - rewrite N.shiftr_div_pow2, N.pow_add_r, N.pow_mul_r in Et.
    change (2^2) with 4 in Et. change (2^1) with 2 in Et.
    pose proof (N.pow_nonzero 4 (N.of_nat (S p)) ltac:(discriminate)).
    apply N.div_small_iff in Et; lia.
  - destruct (loan_words _ _ _ _ _ _ _ _ HI Eg Et) as
      (W & W' & _ & _ & _ & Hn & Hl' & Hv' & HD' & _ & _ & _ & E & H).
    replace (6 * LpN p + 2) with (2 * 4 ^ N.of_nat (S p)) in E
      by (pose proof (lin3e0_fastphi.LpN_q p); lia).
    specialize (Hcr W' Hn Hl' E). rewrite HD' in Hcr.
    pose proof (T_rel W') as T.
    replace (Tv W') with (3 * (rho - (2 * LpN p - borrowBit x)) - (Dnext b D + 3 * borrowBit x)) in Hcr by lia.
    cbv zeta. rewrite Hcr. eexists. reflexivity.
Qed.
Lemma fits_le j T D E : D <= E -> fits j T E = true -> fits j T D = true.
Proof.
  unfold fits. cbv zeta. intros H F. apply andb_prop in F as [B F].
  apply andb_true_intro. split; [|exact F]. apply N.leb_le in B. apply N.leb_le. lia.
Qed.
Local Open Scope Z_scope.
Definition pw (n : nat) : Z := 4 ^ Z.of_nat n.
Lemma pw_add a b : pw (a + b) = pw a * pw b.
Proof. unfold pw. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma pw_pos n : 0 < pw n.
Proof. unfold pw. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pw_S n : pw (S n) = 4 * pw n.
Proof. unfold pw. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
(* 1 + 16 + ... + 16^(j-1), with the sign reversed. This is also
   an inverse of 15 modulo 4^j. *)
Definition inv15 j := (1 - pw (j+j)) / 15.
Lemma inv15_ok j : 15 * inv15 j + pw j * pw j = 1.
Proof.
  unfold inv15. rewrite pw_add. induction j as [|j IH]; [reflexivity|].
  rewrite pw_S.
  replace (1 - 4 * pw j * (4 * pw j)) with (1 - pw j * pw j + (-pw j * pw j) * 15) by ring.
  rewrite Z.div_add by lia. lia.
Qed.
(* A block multiplies the previous value by four, then subtracts
   2 * 4^(q+1) at the new height q. The value after k+1 blocks, and
   the affine quantity that simply quadruples at each further block. *)
Definition Uz (T : Z) (p k : nat) :=
  pw k * T + 2 * pw (S (p-k)) * inv15 (S k).
Lemma Uz_balance k T p : (k <= p)%nat ->
  15 * Uz T p k = pw k * (15 * T - 32 * pw (S p)) + 2 * pw (S (p - k)).
Proof.
  intro H. unfold Uz.
  replace (pw (S p)) with (pw (S (p-k)) * pw k) by (rewrite <- pw_add; f_equal; lia).
  replace (2 * pw (S (p-k))) with
    (2 * pw (S (p-k)) * (15 * inv15 (S k) + pw (S k) * pw (S k))) at 2
    by (rewrite inv15_ok; ring).
  rewrite (pw_S k). ring.
Qed.
Lemma Uz_0 T p : Uz T p 0 = T - 2 * pw (S p).
Proof.
  unfold Uz. rewrite Nat.sub_0_r. change (pw 0) with 1%Z. change (inv15 1) with (-1)%Z. ring.
Qed.
Lemma Uz_step T p k : (S k <= p)%nat -> Uz (4 * Uz T p 0) (Nat.pred p) k = Uz T p (S k).
Proof.
  intro H. destruct p as [|p]; [lia|]. cbn [Nat.pred]. rewrite Uz_0.
  apply Z.mul_cancel_l with 15%Z; [lia|]. rewrite !Uz_balance by lia.
  cbn [Nat.sub]. rewrite (pw_S k), (pw_S (S p)). ring.
Qed.
Lemma Uz_mono T p k : (S k <= p)%nat -> Uz T p (S k) <= 4 * Uz T p k.
Proof.
  intro H. pose proof (Uz_balance _ T p H) as A.
  pose proof (Uz_balance k T p ltac:(lia)) as B.
  replace (p-k)%nat with (S (p-S k)) in B by lia.
  rewrite (pw_S k), <- Z.mul_assoc in A.
  rewrite (pw_S (S (p-S k))) in B. pose proof (pw_pos (S (p-S k))). lia.
Qed.
Lemma Uz_nonneg T0 p0 M : forall k, (k <= M)%nat -> (M <= p0)%nat -> 0 <= Uz T0 p0 M -> 0 <= Uz T0 p0 k.
Proof.
  induction M as [|M IH]; intros k Hk HM H.
  - replace k with O by lia. exact H.
  - destruct (Nat.eq_dec k (S M)) as [->|Hne]; [exact H|].
    apply IH; [lia|lia|]. pose proof (Uz_mono T0 p0 M ltac:(lia)). lia.
Qed.
Local Close Scope Z_scope.
Definition gS2C (p0 m : nat) : N := 2 * 4 ^ N.of_nat (p0 + 2 - m) * ((4 ^ N.of_nat m - 1) / 3).
Lemma gS2C_0 p0 : gS2C p0 0 = 0.
Proof. unfold gS2C. cbn. apply N.mul_0_r. Qed.
Lemma gS2C_S p0 m : (S m <= p0)%nat -> gS2C p0 (S m) = 6 * LpN p0 + 2 + gS2C (Nat.pred p0) m.
Proof.
  intro Hm. destruct p0 as [|p0]; [lia|]. cbn [Nat.pred]. unfold gS2C.
  replace (S p0 + 2 - S m)%nat with (p0 + 2 - m)%nat by lia.
  assert (Ediv : (4 ^ N.of_nat (S m) - 1) / 3 = 4 ^ N.of_nat m + (4 ^ N.of_nat m - 1) / 3).
  { rewrite pow4_S.
    replace (4 * 4 ^ N.of_nat m - 1) with ((4 ^ N.of_nat m - 1) + 4 ^ N.of_nat m * 3) by (pose proof (pow4_pos m); lia).
    rewrite N.div_add by lia. lia. }
  rewrite Ediv.
  assert (Epow : 4 ^ N.of_nat (p0 + 2 - m) * 4 ^ N.of_nat m = 4 ^ N.of_nat (S (S p0))).
  { rewrite <- N.pow_add_r. f_equal. lia. }
  pose proof (LpN_q (S p0)) as EQ. nia.
Qed.
Theorem fsRun_regW M : forall P rho D b p0, InvB P rho D b -> (1 <= M <= p0)%nat -> 2 * 4 ^ N.of_nat (S p0) <= 3 * rho - D ->
  (forall k, (k < M)%nat -> fits windowSize (Z.to_N (Uz (Z.of_N (3 * rho - D + bD b)) p0 k)) (4 * N.of_nat (P + k)) = true) ->
  (0 <= Uz (Z.of_N (3 * rho - D + bD b)) p0 (M - 1))%Z ->
  exists k rho' D', fsRun P rho D b (regGaps p0 M) = Some (k, rho', D') /\
    InvB (P + M) rho' D' pDp /\ Z.of_N (3 * rho' - D') = (4 * Uz (Z.of_N (3 * rho - D + bD b)) p0 (M - 1))%Z /\
    3 * k + D' + bD b = gS2C p0 M + D.
Proof.
  induction M as [|M IH]; intros P rho D b p0 HI HM HT Hw HU; [lia|].
  set (T0 := Z.of_N (3 * rho - D + bD b)) in *. replace (S M - 1)%nat with M in HU by lia.
  assert (HU0 : (0 <= Uz T0 p0 0)%Z) by (apply (Uz_nonneg _ _ M); lia).
  assert (Hp : (1 <= p0)%nat) by lia.
  destruct (fs8_some P rho D b p0 Hp HI HT) as [[[k1 rho2] D2] Hf].
  { intros W' Hn Hl ET. specialize (Hw O ltac:(lia)). rewrite Nat.add_0_r in Hw.
    pose proof (sD_NF_bnd _ Hn) as Hb. rewrite Hl in Hb.
    replace (Tv W') with (Z.to_N (Uz T0 p0 0)); [exact (fits_le _ _ _ _ (proj2 Hb) Hw)|].
    symmetry.
    pose proof HU0 as HU0'. rewrite Uz_0 in HU0' |- *. unfold T0, pw in *.
    apply N2Z.inj. rewrite Z2N.id by exact HU0'.
    rewrite <- ET. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. lia. }
  destruct (fastStep8_facts _ _ _ _ _ _ _ _ HI Hf) as (_ & _ & _ & ET2 & HD2 & EK1).
  destruct (fastStep8_ok P true rho D b _ 0 k1 rho2 D2 HI Hf) as [_ HI2].
  assert (EG : 6 * LpN p0 + 2 = 2 * 4 ^ N.of_nat (S p0)) by (pose proof (LpN_q p0); lia).
  rewrite EG in ET2, EK1.
  assert (ET2z : Z.of_N (3 * rho2 - D2) = (4 * Uz T0 p0 0)%Z).
  { rewrite Uz_0, ET2. unfold T0, pw. rewrite N2Z.inj_mul, N2Z.inj_sub.
    - rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity.
    - rewrite Uz_0 in HU0. unfold pw, T0 in HU0. apply N2Z.inj_le.
      rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. lia. }
  change (regGaps p0 (S M)) with ((6 * LpN p0)%N :: regGaps (Nat.pred p0) M).
  cbn [fsRun]. rewrite Hf. destruct M as [|M].
  - cbn [regGaps fsRun]. exists (k1 + 0), rho2, D2. split; [reflexivity|].
    replace (P + 1)%nat with (S P) by lia. split; [exact HI2|]. split; [exact ET2z|].
    rewrite (gS2C_S p0 0), gS2C_0 by lia. rewrite !N.add_0_r. lia.
  - destruct (IH (S P) rho2 D2 pDp (Nat.pred p0) HI2 ltac:(lia)) as
      (k & rho' & D' & Hr & HI' & EU & EK).
    + assert (H1 : (0 <= Uz T0 p0 1)%Z) by (apply (Uz_nonneg _ _ (S M)); lia).
      rewrite <- (Uz_step T0 p0 0) in H1 by lia. rewrite (Uz_0 (4 * Uz T0 p0 0)) in H1. unfold pw in H1.
      rewrite <- ET2z in H1. apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z.
      change (Z.of_N 2) with 2%Z. change (Z.of_N 4) with 4%Z. lia.
    + intros k Hk. cbn [bD]. rewrite N.add_0_r, ET2z, Uz_step by lia.
      replace (S P + k)%nat with (P + S k)%nat by lia. apply Hw. lia.
    + cbn [bD]. rewrite N.add_0_r, ET2z, Uz_step by lia.
      replace (S (S M - 1))%nat with (S M) by lia. exact HU.
    + cbn [bD] in EU, EK. rewrite N.add_0_r in EU, EK.
      replace (S M - 1)%nat with M in EU by lia.
      rewrite Hr. exists (k1 + k), rho', D'. split; [reflexivity|].
      replace (P + S (S M))%nat with (S P + S M)%nat by lia. split; [exact HI'|].
      split; [rewrite EU, ET2z, Uz_step by lia; reflexivity|].
      rewrite (gS2C_S p0 (S M)) by lia. lia.
Qed.
Local Open Scope Z_scope.
Definition vwin p j := (2 * pw (S p) * inv15 j) mod pw j.
Lemma Uz_far T p k j : (j <= k)%nat -> (k <= p)%nat ->
  Uz T p k mod pw j = vwin (p - k) j.
Proof.
  intros Hj Hk. pose proof (Uz_balance k T p Hk) as E.
  replace (pw k) with (pw j * pw (k-j)) in E by (rewrite <- pw_add; f_equal; lia).
  set (u := Uz T p k) in *.
  replace u with (2 * pw (S (p-k)) * inv15 j +
    (pw j * u + pw (k-j) * (15 * T - 32 * pw (S p)) * inv15 j) * pw j).
  - apply Z_mod_plus_full.
  - replace (2 * pw (S (p-k))) with (15*u - pw j*pw (k-j)*(15*T-32*pw (S p))) by lia.
    transitivity ((15 * inv15 j + pw j * pw j) * u); [ring|rewrite inv15_ok; ring].
Qed.
Lemma vwin_zero p j : (j <= S p)%nat -> vwin p j = 0.
Proof.
  intro H. unfold vwin. replace (pw (S p)) with (pw (S p-j) * pw j) by (rewrite <- pw_add; f_equal; lia).
  replace (2 * _ * _) with ((2 * pw (S p-j) * inv15 j) * pw j) by ring.
  apply Z_mod_mult.
Qed.
Local Close Scope Z_scope.
(* After j+1 steps the initial value has disappeared modulo 4^(j+1).
   Only p = 1,...,j can then have a nonzero residue. Check these once
   for the largest allowed correction. The value p = 0 is never used. *)
Definition maxCorrection := 4 ^ N.of_nat (windowSize - 1).
Lemma far_fits p : (1 <= p)%nat ->
  fits windowSize (Z.to_N (vwin p (S windowSize))) maxCorrection = true.
Proof.
  intro Hp. destruct (Nat.le_gt_cases windowSize p) as [H|H].
  - rewrite vwin_zero by lia. reflexivity.
  - assert (A : forallb (fun q => fits windowSize (Z.to_N (vwin q (S windowSize))) maxCorrection)
                          (seq 1 windowSize) = true) by reflexivity.
    rewrite forallb_forall in A. apply A, in_seq. lia.
Qed.
Lemma lowPart_Z j u : (0 <= u)%Z ->
  lowPart j (Z.to_N u) = Z.to_N (u mod pw (S j)).
Proof.
  intro H. pose proof (pw_pos (S j)). rewrite lowPart_mod, Z2N.inj_mod by lia.
  unfold pw. rewrite <- nat_N_Z, Z2N.inj_pow by lia. rewrite N2Z.id. reflexivity.
Qed.
Lemma fits_far j T p k d : (0 <= Uz T p k)%Z -> (S j <= k)%nat -> (k <= p)%nat ->
  fits j (Z.to_N (Uz T p k)) d = fits j (Z.to_N (vwin (p-k) (S j))) d.
Proof.
  intros H Hj Hp. assert (B : (0 <= vwin (p-k) (S j))%Z) by (unfold vwin; apply Z.mod_pos_bound, pw_pos).
  unfold fits. rewrite (lowPart_Z _ _ H), (Uz_far _ _ _ _ Hj Hp), (lowPart_Z _ _ B).
  unfold vwin. rewrite Z.mod_mod by (pose proof (pw_pos (S j)); lia). reflexivity.
Qed.
Definition trainChk (P : nat) (T0 : N) (b : ps) (p0 M : nat) : bool :=
  let high := 4 * (N.of_nat P + N.of_nat M) in
  if Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0) && (high <=? maxCorrection) then
    let u := Z.of_N (T0 + bD b) in
    if (0 <=? Uz u p0 (M - 1))%Z then
      forallb (fun k => fits windowSize (Z.to_N (Uz u p0 k)) high) (seq 0 (Nat.min M (S windowSize)))
    else false
  else false.
Theorem trainChk_sound P rho D b p0 M : InvB P rho D b -> trainChk P (3 * rho - D) b p0 M = true ->
  (1 <= M <= p0)%nat /\ exists k rho' D', fsRun P rho D b (regGaps p0 M) = Some (k, rho', D') /\
    InvB (P + M) rho' D' pDp /\ Z.of_N (3 * rho' - D') = (4 * Uz (Z.of_N (3 * rho - D + bD b)) p0 (M - 1))%Z /\
    3 * k + D' + bD b = gS2C p0 M + D.
Proof.
  intro HI. unfold trainChk. cbv zeta. destruct (_ && _)%bool eqn:E; [|discriminate].
  apply andb_prop in E as [E Eh]. apply andb_prop in E as [E ET]. apply andb_prop in E as [H1 H2].
  apply Nat.leb_le in H1, H2. apply N.leb_le in Eh, ET.
  set (u := Z.of_N (3 * rho - D + bD b)).
  destruct (0 <=? Uz u p0 (M - 1))%Z eqn:U; [|discriminate].
  apply Z.leb_le in U.
  intro Init. split; [lia|]. apply (fsRun_regW M P rho D b p0 HI (conj H1 H2) ET); [|exact U].
  intros k Hk. fold u. destruct (Nat.lt_ge_cases k (S windowSize)) as [Hj|Hj].
  - rewrite forallb_forall in Init. specialize (Init k (proj2 (in_seq _ _ _) (conj (Nat.le_0_l k)
      (Nat.min_glb_lt M (S windowSize) k Hk Hj)))). cbv beta in Init.
    eapply fits_le; [|exact Init]. lia.
  - assert (A : (0 <= Uz u p0 k)%Z) by (apply (Uz_nonneg _ _ (M - 1)); lia).
    eapply fits_le with (E := maxCorrection); [lia|].
    rewrite fits_far by lia. apply far_fits. lia.
Qed.
End lin3r14_win.
