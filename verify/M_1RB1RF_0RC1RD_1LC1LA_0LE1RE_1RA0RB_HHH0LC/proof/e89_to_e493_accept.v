(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import c4_to_e30_gen e15_to_e17_bval e21_to_e196_balance e22_aend_to_aend e35_to_e702_origin e83_to_e105_model e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e89_tokj.
Import List lin3e8_arith lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law lin3e89_arr lin3e36_ar lin3b1_jump.
Local Open Scope Z_scope.
Import lin3e105_model.
Lemma Bq_lower ka : 240*p2 (pK ka+3) <= Bq ka.
Proof.
  unfold Bq. cbv zeta. rewrite !p2_pow. set (p:=pK ka). assert (P:0<=p) by (unfold p,pK;lia).
  assert (2^(p+2) <= 2^(2*p+5)) by (apply Z.pow_le_mono_r;lia).
  assert (A:2^(p+3+4)<=2^(3*p+7)) by (apply Z.pow_le_mono_r;lia).
  rewrite (Z.pow_add_r 2 (p+3) 4) in A by lia. change (2^4) with 16 in A. lia.
Qed.
Lemma Bq_pos ka : 1 <= Bq ka.
Proof. pose proof (Bq_lower ka) as H. rewrite p2_pow in H. unfold pK in H. lia. Qed.

(* Moving across one row multiplies its price by 1021/256.
   After clearing the factor of five, the token is affine in that price. *)
Lemma tokJ_row ka i j : (2 <= j)%nat -> (2*j<=i)%nat ->
  tokJ ka i (S j) = 4*tokJ ka i j - 3*tokJ ka (i-2) j /\ tokJ ka i (S j) < tokJ ka i j.
Proof.
  intros J I. pose proof (tokJ_linear ka i j ltac:(lia)) as A.
  pose proof (tokJ_linear ka i (S j) ltac:(lia)) as B.
  pose proof (tokJ_linear ka (i-2) j ltac:(lia)) as C.
  assert (U:Yq ka i j = 256*Yq ka (i-2) j).
  { rewrite <-(Yq_shift ka (i-2) j ltac:(lia)). f_equal. lia. }
  assert (V:Yq ka i (S j) = 1021*Yq ka (i-2) j) by (pose proof (Yq_step ka i j J ltac:(lia)); lia).
  rewrite U in A. rewrite V in B.
  assert (0<(5*Bq ka-1)*Yq ka (i-2) j).
  { apply Z.mul_pos_pos; [pose proof (Bq_pos ka)|destruct (Yq_shape ka (i-2) j ltac:(lia)) as (z & E & H)]; lia. }
  lia.
Qed.
(* The formula is integral at every index.  F is 1 modulo 3 and
   its square is 1 modulo 15. *)
Lemma tok1_15 ka i : (3 <= ka)%nat -> 15 * tok1 ka i = tok15 ka i.
Proof.
  intro K. pose proof (fZ_pow ka K) as F.
  destruct (pow16 (Z.of_nat (P0K ka + 2)) ltac:(lia)) as [s S15].
  assert (A : fZ ka * fZ ka = 1 + 15 * s).
  { rewrite F, <- Z.pow_add_r, <- S15 by lia. change 16 with (4^2). rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  assert (B : fZ ka = 3 * Z.of_N (LpN (S (P0K ka))) + 1).
  { rewrite F, <- pow4_L. f_equal. lia. }
  unfold tok1, tok15, fee15. rewrite A. lia.
Qed.
Definition KRv (ka : nat) : Z := p2 (4 * pK ka + 9) - 18 * pK ka - 30.
(* Jumping two positions gives the second amount from the bill for
   the first, at every index including the early unaligned ones. *)
Theorem tok2_alg ka i : (3 <= ka)%nat ->
  5 * tokJ ka (i + 2) 2 = 5 * (KRv ka + 6) - 15 * (tok1 ka i - 2 - room_at ka (i + 2)) + fee15 ka (i + 2).
Proof.
  intro K. rewrite token_exact by lia. cbv zeta.
  rewrite !Z.mul_sub_distr_l, (tok1_15 ka i K).
  set (a := 2 ^ pK ka). set (l := Z.of_N (lK ka)).
  assert (KR : KRv ka = 512 * a^4 - 18 * pK ka - 30).
  { unfold KRv, a. rewrite p2_pow, Z.pow_add_r by (unfold pK; lia).
    rewrite Z.mul_comm, (Z.mul_comm 4), Z.pow_mul_r by (unfold pK; lia). ring. }
  assert (G2 : Z.of_N (GK ka (i+2)) = 256 * Z.of_N (GK ka i) + 17 * dZK ka).
  { rewrite <- (gk_GK ka K i 2). cbn [lin3e21_res.gk]. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 16) with 16. unfold dZK. lia. }
  assert (W : Z.of_N (WK ka) = 2 * a).
  { rewrite N2Z.inj_pow, nat_N_Z. unfold a, pK, PbK. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  assert (L : 3 * Z.of_N (LpN (P0K ka)) + 1 = 4 * a^2).
  { rewrite <- pow4_L, (WWZ ka K), W. ring. }
  assert (P : pK ka = 23 * l + 4) by (unfold pK, P0K, l; lia).
  assert (U : uK ka = 3 * l + 1) by (unfold uK; apply lK_Z; lia).
  assert (I : 16 ^ Z.of_nat i = 5 * Z.of_N (Ai i) + 1).
  { rewrite <- (nat_N_Z i). change 16 with (Z.of_N 16) at 1. rewrite <- N2Z.inj_pow. pose proof (Ai_5 i). unfold p16 in *. lia. }
  assert (Y : Yq ka (i+2) 2 = 4 * 1479 * cqK ka * (5 * Z.of_N (Ai i) + 1)).
  { pose proof (Yq2 ka (i+2) ltac:(lia)). rewrite Nat2Z.inj_add, Z.pow_add_r, I in H by lia. lia. }
  rewrite KR, Y. unfold tok15, room_at, fee15, price_at. rewrite G2.
  unfold fZ, wZ, dZK, cqK. rewrite (GKZ ka K), (dZ ka K), W, U.
  rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 16) with 16. rewrite I.
  unfold Gz, dz, cz. change (pZ ka) with (pK ka). fold l. rewrite P.
  ring_simplify. lia.
Qed.
Theorem tokJ_anti ka i j j' : (2 <= j)%nat -> (j <= j')%nat -> (2 * j' <= i + 2)%nat -> tokJ ka i j' <= tokJ ka i j.
Proof.
  intros Hj Hjj. induction Hjj as [|j' Hjj IH]; intro Hi; [lia|].
  pose proof (tokJ_row ka i j' ltac:(lia) ltac:(lia)). specialize (IH ltac:(lia)). lia.
Qed.
End lin3e89_tokj.

Module lin3e92_crossz.
Import lin3e15_cross List Znumtheory Zpow_facts lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e89_tokj lin3e35_wok.
Local Open Scope Z_scope.
Definition capK (ka : nat) : Z := p2 (4 * pK ka + 7) + 27.
Definition valOK (ka i j : nat) : Prop := 2 * Z.of_nat (hK ka) + 2 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Lemma mZ_2 h : mZ h = 2 ^ (2 * Z.of_nat h + 2).
Proof.
  unfold mZ. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Lemma mZ_div2 h e : 2 * Z.of_nat h + 2 <= e -> (mZ h | 2 ^ e).
Proof.
  intro H. rewrite mZ_2. apply pow_divide. lia.
Qed.
Lemma mZ_rp5 h : rel_prime (mZ h) 5.
Proof. unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity. Qed.
Lemma mZ_rp3 h : rel_prime (mZ h) 3.
Proof. unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity. Qed.
Lemma pK_l ka : pK ka = 23 * Z.of_N (lK ka) + 4.
Proof. unfold pK, P0K. lia. Qed.
Lemma lK_lin ka : (1 <= ka)%nat -> 4 * Z.of_nat ka - 3 <= Z.of_N (lK ka).
Proof. intro H. unfold lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma uK_l ka : (1 <= ka)%nat -> uK ka = 3 * Z.of_N (lK ka) + 1.
Proof. intro H. unfold uK. apply lK_Z. exact H. Qed.
Lemma pK_big ka : (1 <= ka)%nat -> 92 * Z.of_nat ka - 65 <= pK ka.
Proof. intro H. rewrite pK_l. pose proof (lK_lin ka H). lia. Qed.
Lemma Yq_form ka i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  exists z, Yq ka i j = 5 * z + 2 /\ 0 <= z.
Proof.
  intros Hj He. destruct (lin3e105_model.Yq_shape ka i j He) as (z & E & H).
  exists (2+12*z). split; lia.
Qed.
Lemma Yq_div ka i j : valOK ka i j -> (mZ (hK ka) | Yq ka i j).
Proof.
  intro H. unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. exact H.
Qed.
Lemma register_value ka i j r : (3<=ka)%nat ->
  0<=4*Z.of_nat i-6-8*Z.of_nat (j-2) -> KRv ka+6-3*r=tokJ ka i j ->
  255*r+crK ka=17*Yq ka i j*(5*Bq ka-1).
Proof.
  intros K E R. pose proof (lin3e105_model.tokJ_linear ka i j E) as T. unfold KRv in R.
  assert (W:p2 (pK ka+3)=4*2^Z.of_nat (PbK ka)).
  { change 4 with (2^2). rewrite p2_pow,<-Z.pow_add_r by lia. f_equal. unfold pK,PbK. lia. }
  rewrite W in T. unfold crK. fold (uK ka). pose proof (pK_l ka). pose proof (uK_l ka ltac:(lia)). lia.
Qed.
Lemma div_mod_eq M x c : 0 < M -> (M | x - c) -> c mod M = c -> x mod M = c.
Proof.
  intros HM [q Hq] Hc. replace x with (c + q * M) by lia. rewrite Z.mod_add by lia. exact Hc.
Qed.
Theorem rem_res ka i j r : (3 <= ka)%nat -> valOK ka i j ->
  KRv ka+6-3*r=tokJ ka i j -> r mod mZ (hK ka) = clK ka.
Proof.
  intros K V R. pose proof (register_value ka i j r K ltac:(unfold valOK in V;lia) R).
  pose proof (mZ_pos (hK ka)) as M.
  apply div_mod_eq; [exact M| |unfold clK; apply Z.mod_mod;lia].
  apply (Gauss _ 255).
  - replace (255*(r-clK ka)) with (17*Yq ka i j*(5*Bq ka-1)-(crK ka+255*clK ka)) by lia.
    apply Z.divide_sub_r.
    + apply Z.divide_mul_l, Z.divide_mul_r, Yq_div. exact V.
    + apply Z.mod_divide; [lia|exact (res_K ka K)].
  - unfold mZ. apply rel_prime_sym, rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Local Notation P := (PK ka).
Lemma KRv_eq : KR P = KRv ka.
Proof.
  rewrite (KR_K ka Hk). unfold KRv. rewrite p2_pow.
  pose proof (pow_L P) as E. replace (Z.of_nat (2 * P + 3)) with (4 * pK ka + 7) in E by (unfold PK, pK; lia).
  replace (4 * pK ka + 9) with (4 * pK ka + 7 + 2) by ring. rewrite Z.pow_add_r by (unfold pK; lia). rewrite E.
  change (2 ^ 2) with 4. unfold PK, pK. lia.
Qed.
Lemma capK_L : capK ka = 6 * Z.of_N (LpN P) + 29.
Proof.
  unfold capK. rewrite p2_pow. pose proof (pow_L P) as E.
  replace (Z.of_nat (2 * P + 3)) with (4 * pK ka + 7) in E by (unfold PK, pK; lia). lia.
Qed.
Lemma tok_ub i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  tokJ ka i j <= KRv ka - 27 * Z.of_nat P - 321.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_linear ka i j He) as T.
  destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  pose proof (Bq_lower ka) as B. pose proof (pK_big ka ltac:(lia)) as L.
  assert (pK ka+3<p2 (pK ka+3)) by (rewrite p2_pow;apply Z.pow_gt_lin_r;lia).
  assert ((5*Bq ka-1)*2 <= (5*Bq ka-1)*Yq ka i j) by (apply Z.mul_le_mono_nonneg_l;lia).
  pose proof (uK_l ka ltac:(lia)). pose proof (pK_l ka). unfold KRv,PK,pK in *. lia.
Qed.
Theorem rem_range r t : KR P + 6 - 3 * r = t -> capK ka <= t -> t <= KRv ka - 27 * Z.of_nat P - 321 -> RangeZ P r.
Proof.
  intros E Hc Hu. rewrite capK_L in Hc. rewrite <- KRv_eq in Hu. pose proof (KR_K ka Hk) as EK. pose proof (AP_K ka Hk) as EA.
  unfold RangeZ, RloN. rewrite EA.
  assert (E4 : 2 * 4 ^ Z.of_nat (S P) = 6 * Z.of_N (LpN P) + 2).
  { rewrite <- pow_L. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia.
    replace (Z.of_nat (2 * P + 3)) with (1 + 2 * Z.of_nat (S P)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite E4. lia.
Qed.
Lemma capK_big : 4098 <= capK ka.
Proof.
  unfold capK. rewrite p2_pow. pose proof (pK_big ka ltac:(lia)) as Hp.
  assert (2 ^ 12 <= 2 ^ (4 * pK ka + 7)) by (apply Z.pow_le_mono_r; lia). change (2 ^ 12) with 4096 in *. lia.
Qed.
Lemma valOK_i i j : (2 <= j)%nat -> valOK ka i j -> (2 * j + 1 <= i)%nat.
Proof. unfold valOK. pose proof (h_bd ka Hk). lia. Qed.
Lemma land_tok i j r : (2 <= j)%nat -> valOK ka i j -> capK ka <= tokJ ka i j -> KR P + 6 - 3 * r = tokJ ka i j ->
  0 <= r /\ LandP P (Z.to_N r).
Proof.
  intros Hj Hv Hc E.
  assert (HR : RangeZ P r).
  { apply (rem_range r _ E Hc). apply tok_ub; [exact Hj|]. unfold valOK in Hv. lia. }
  assert (H0 : 0 <= r) by (destruct HR as [A _]; lia).
  split; [exact H0|].
  apply (Wok_land P (hK ka) (clK ka)); [apply wok_K; exact Hk | | rewrite Z2N.id by exact H0; exact HR].
  rewrite Z2N.id by exact H0. apply (rem_res ka i j r Hk Hv). rewrite <-KRv_eq. exact E.
Qed.
End K.
End lin3e92_crossz.
