From Coq Require Import Lia List Arith NArith ZArith Bool Znumtheory Zpow_facts.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e89_tokj lin3e92_wok.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition capK (ka : nat) : Z := p2 (4 * pK ka + 7) + 27.
Definition valOK (ka i j : nat) : Prop := 2 * Z.of_nat (hS ka) + 2 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Lemma mZ_2 h : mZ h = 2 ^ (2 * Z.of_nat h + 2).
Proof.
  unfold mZ. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Lemma mZ_div2 h e : 2 * Z.of_nat h + 2 <= e -> (mZ h | 2 ^ e).
Proof.
  intro H. rewrite mZ_2. exists (2 ^ (e - (2 * Z.of_nat h + 2))). rewrite <- Z.pow_add_r by lia. f_equal. lia.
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
  intros Hj He. set (t := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)).
  assert (Ht : 0 <= t) by (unfold t; lia).
  rewrite (Yq_Y0 ka i j t Hj Ht) by (unfold t; lia).
  destruct (mod5_ex _ _ (Y0_mod ka (j - 2) t Ht)) as [z Ez]. pose proof (Y0_pos ka (j - 2) t Ht). exists z. split; [exact Ez | lia].
Qed.
Lemma tokJ_5 ka i j z : Yq ka i j = 5 * z + 2 ->
  tokJ ka i j = p2 (4 * pK ka + 9) + 3 * p2 (pK ka + 3) - (5 * z + 2) * Bq ka + (64 * uK ka + 21 + z).
Proof.
  intro E. unfold tokJ. cbv zeta. rewrite E.
  replace (320 * uK ka + 103 + (5 * z + 2)) with ((64 * uK ka + 21 + z) * 5) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma Yq_div ka i j : valOK ka i j -> (mZ (hS ka) | Yq ka i j).
Proof.
  intro H. unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. exact H.
Qed.
Theorem tok_res ka i j : (3 <= ka)%nat -> (2 <= j)%nat -> valOK ka i j ->
  (mZ (hS ka) | tokJ ka i j - (KRv ka + 6 - 3 * clS ka)).
Proof.
  intros Hk Hj Hv. pose proof (hS_bd ka) as Hh. pose proof (pK_big ka ltac:(lia)) as Hp.
  destruct (Yq_form ka i j Hj ltac:(unfold valOK in Hv; lia)) as (z & Ez & _).
  apply (Gauss _ 5); [|apply mZ_rp5].
  replace (5 * (tokJ ka i j - (KRv ka + 6 - 3 * clS ka)))
    with (15 * 2 ^ (pK ka + 3) + (- (5 * Bq ka - 1)) * Yq ka i j + (15 * clS ka - 107 + 1010 * 4 ^ Z.of_nat ka)).
  2:{ rewrite (tokJ_5 ka i j z Ez), Ez. unfold KRv. rewrite !p2_pow. fold (uK ka). rewrite (pK_l ka), (uK_l ka ltac:(lia)). ring. }
  apply Z.divide_add_r; [apply Z.divide_add_r|].
  - apply Z.divide_mul_r. apply mZ_div2. lia.
  - apply Z.divide_mul_r. apply Yq_div. exact Hv.
  - apply clS_15. exact Hk.
Qed.
Lemma clS_rng ka : clS ka mod mZ (hS ka) = clS ka.
Proof. unfold clS. apply Z.mod_mod. pose proof (mZ_pos (hS ka)). lia. Qed.
Lemma div_mod_eq M x c : 0 < M -> (M | x - c) -> c mod M = c -> x mod M = c.
Proof.
  intros HM [q Hq] Hc. replace x with (c + q * M) by lia. rewrite Z.mod_add by lia. exact Hc.
Qed.
Theorem rem_res ka i j K r : (3 <= ka)%nat -> (2 <= j)%nat -> valOK ka i j -> K = KRv ka ->
  K + 6 - 3 * r = tokJ ka i j -> r mod mZ (hS ka) = clS ka.
Proof.
  intros Hk Hj Hv EK E. pose proof (tok_res ka i j Hk Hj Hv) as D.
  apply div_mod_eq; [apply mZ_pos| |apply clS_rng].
  apply (Gauss _ 3); [|apply mZ_rp3].
  replace (3 * (r - clS ka)) with (- (tokJ ka i j - (KRv ka + 6 - 3 * clS ka))) by lia.
  apply Z.divide_opp_r. exact D.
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
  intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  rewrite (tokJ_5 ka i j z Ez). unfold KRv, Bq. cbv zeta. rewrite !p2_pow.
  set (p := pK ka). pose proof (pK_big ka ltac:(lia)) as Hp. fold p in Hp.
  assert (Hp0 : 0 <= p) by lia.
  set (w := 2 ^ p).
  assert (Hw : p < w) by (apply Z.pow_gt_lin_r; lia).
  assert (Hu : uK ka <= p) by (rewrite (uK_l ka ltac:(lia)); unfold p; rewrite pK_l; lia).
  assert (Hu0 : 0 <= uK ka) by (rewrite (uK_l ka ltac:(lia)); lia).
  replace (2 ^ (p + 3)) with (8 * w) by (unfold w; rewrite Z.pow_add_r by lia; ring).
  replace (2 ^ (3 * p + 7)) with (128 * (w * w * w)) by (unfold w; rewrite <- !Z.pow_add_r by lia; replace (3 * p + 7) with (p + p + p + 7) by ring; rewrite (Z.pow_add_r 2 (p + p + p) 7) by lia; ring).
  replace (2 ^ (2 * p + 5)) with (32 * (w * w)) by (unfold w; rewrite <- !Z.pow_add_r by lia; replace (2 * p + 5) with (p + p + 5) by ring; rewrite (Z.pow_add_r 2 (p + p) 5) by lia; ring).
  replace (2 ^ (p + 2)) with (4 * w) by (unfold w; rewrite Z.pow_add_r by lia; ring).
  replace (Z.of_nat P) with (2 * p + 2) by (unfold p, pK, PK; lia).
  assert (W1 : 1 <= w) by lia.
  assert (W2 : w * 1 <= w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (W3 : w * w * 1 <= w * w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  set (B := 15 * (128 * (w * w * w)) + 3 * (32 * (w * w)) - 4 * w).
  assert (HB : 1920 * w <= B - 1) by (unfold B; lia).
  assert (HzB : (5 * z + 2) * 1 <= (5 * z + 2) * (B - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (H2B : 2 * (B - 1) <= (5 * z + 2) * (B - 1)) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace ((5 * z + 2) * B) with ((5 * z + 2) * (B - 1) + (5 * z + 2)) by ring. lia.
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
Lemma tok_prev i j : (2 <= j)%nat -> (2 * j <= i)%nat -> tokJ ka i j <= tokJ ka (i - 2) j.
Proof.
  intros Hj Hi. pose proof (tokJ_step ka i j Hj Hi). pose proof (tokJ_dec ka i j Hj Hi). lia.
Qed.
Lemma valOK_anti i j j' : (j <= j')%nat -> valOK ka i j' -> valOK ka i j.
Proof. unfold valOK. lia. Qed.
Lemma valOK_i i j : (2 <= j)%nat -> valOK ka i j -> (2 * j + 1 <= i)%nat.
Proof. unfold valOK. pose proof (hS_bd ka). lia. Qed.
Lemma land_tok i j r : (2 <= j)%nat -> valOK ka i j -> capK ka <= tokJ ka i j -> KR P + 6 - 3 * r = tokJ ka i j ->
  0 <= r /\ LandP P (Z.to_N r).
Proof.
  intros Hj Hv Hc E.
  assert (HR : RangeZ P r).
  { apply (rem_range r _ E Hc). apply tok_ub; [exact Hj|]. unfold valOK in Hv. lia. }
  assert (H0 : 0 <= r) by (destruct HR as [A _]; lia).
  split; [exact H0|].
  apply (Wok_land P (hS ka) (clS ka)); [apply wokS_K; exact Hk | | rewrite Z2N.id by exact H0; exact HR].
  rewrite Z2N.id by exact H0. apply (rem_res ka i j (KR P) r Hk Hj Hv KRv_eq E).
Qed.
Definition LandT (i j : nat) : Prop := forall r, KR P + 6 - 3 * r = tokJ ka i j -> 0 <= r /\ LandP P (Z.to_N r).
Theorem land_reg i j : (2 <= j)%nat -> valOK ka i j -> capK ka <= tokJ ka i j -> LandT i j.
Proof. intros Hj Hv Hc r E. exact (land_tok i j r Hj Hv Hc E). Qed.
Theorem crossZ_gen i : forall m j (Xs : list N) (Xl : N) r, (2 <= j)%nat -> (2 * (j + m) <= i + 2)%nat ->
  map Z.of_N Xs = map (tokJ ka (i - 2)) (seq j m) -> (4098 <= Xl)%N ->
  (forall j', (j <= j' < j + m)%nat -> 4098 <= tokJ ka (i - 2) j') ->
  KR P + 6 - 3 * r = tokJ ka i j ->
  (forall j', (j <= j' <= j + m)%nat -> LandT i j') ->
  CrossZ P r (map (fun X => (X - 2)%N) (Xs ++ [Xl])).
Proof.
  induction m as [|m IH]; intros j Xs Xl r Hj Hi EX HXl HG Er HLd.
  - destruct Xs; [|discriminate]. cbn [app map CrossZ].
    destruct (HLd j ltac:(lia) r Er) as [H0 HL]. split; [exact H0|]. split; [exact HL|]. split; [lia | exact I].
  - destruct Xs as [|X Xs]; [discriminate|]. cbn [seq map] in EX. injection EX as EX1 EX2.
    destruct (HLd j ltac:(lia) r Er) as [H0 HL]. pose proof (HG j ltac:(lia)) as Hg.
    cbn [app map CrossZ]. split; [exact H0|]. split; [exact HL|]. split; [lia|].
    apply (IH (S j) Xs Xl); [lia | lia | exact EX2 | exact HXl | intros j' Hj'; apply HG; lia | | intros j' Hj'; apply HLd; lia].
    rewrite (tokJ_step ka i j Hj ltac:(lia)), <- Er, <- EX1. unfold gz. lia.
Qed.
Theorem crossZ_last i : forall m j (Xs : list N) (Xl : N) r, (2 <= j)%nat ->
  map Z.of_N Xs = map (tokJ ka (i - 2)) (seq j m) -> (4098 <= Xl)%N ->
  KR P + 6 - 3 * r = tokJ ka i j ->
  valOK ka i (j + m) -> capK ka <= tokJ ka i (j + m) ->
  CrossZ P r (map (fun X => (X - 2)%N) (Xs ++ [Xl])).
Proof.
  intros m j Xs Xl r Hj EX HXl Er Hv Hc.
  pose proof (valOK_i i (j + m) ltac:(lia) Hv) as Hi. pose proof capK_big as Hcb.
  assert (Hcj : forall j', (j <= j' <= j + m)%nat -> capK ka <= tokJ ka i j').
  { intros j' Hj'. pose proof (tokJ_anti ka i j' (j + m) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  apply (crossZ_gen i m j Xs Xl r Hj ltac:(lia) EX HXl); [ | exact Er | ].
  - intros j' Hj'. pose proof (tok_prev i j' ltac:(lia) ltac:(lia)). pose proof (Hcj j' ltac:(lia)). lia.
  - intros j' Hj'. apply land_reg; [lia | apply (valOK_anti i j' (j + m)); [lia | exact Hv] | apply Hcj; lia].
Qed.
Theorem crossZ_reg i m (Xs : list N) r :
  map Z.of_N Xs = map (tokJ ka (i - 2)) (seq 2 m) ->
  KR P + 6 - 3 * r = tokJ ka i 2 ->
  ((1 <= m)%nat -> valOK ka i (m + 1) /\ capK ka <= tokJ ka i (m + 1)) ->
  CrossZ P r (map (fun X => (X - 2)%N) Xs).
Proof.
  intros EX Er H. destruct m as [|m]; [destruct Xs; [exact I | discriminate]|].
  destruct (H ltac:(lia)) as [Hv Hc].
  assert (Hne : Xs <> []) by (intro E0; subst; discriminate).
  destruct (exists_last Hne) as (Xs0 & Xl & ->).
  rewrite seq_S, !map_app in EX. cbn [map] in EX. apply app_inj_tail in EX as [EX0 EXl].
  pose proof (valOK_i i (S m + 1) ltac:(lia) Hv) as Hi.
  pose proof (tok_prev i (2 + m) ltac:(lia) ltac:(lia)) as Hpv. pose proof capK_big as Hcb.
  replace (S m + 1)%nat with (2 + m)%nat in * by lia.
  apply (crossZ_last i m 2 Xs0 Xl r (le_n 2) EX0 ltac:(lia) Er Hv Hc).
Qed.
Lemma pow2_le a b : 0 <= a -> a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.
Lemma cap_exp i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  4 * Z.of_nat i + 2 * Z.of_nat j + 2 * Z.of_nat ka + 15 <= pK ka -> capK ka <= tokJ ka i j.
Proof.
  intros Hj He Hcap. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  rewrite (tokJ_5 ka i j z Ez). rewrite <- Ez. unfold capK, Bq. cbv zeta.
  set (p := pK ka) in *. pose proof (pK_big ka ltac:(lia)) as Hp. fold p in Hp.
  set (e := 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) in *.
  set (n := Z.of_nat (j - 2)).
  assert (Hn : 0 <= n) by (unfold n; lia).
  assert (HY : Yq ka i j <= 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)).
  { unfold Yq. rewrite p2_pow. fold n e.
    assert (H1 : cqK ka <= 2 ^ (2 * Z.of_nat ka + 5)).
    { unfold cqK, uK. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. rewrite Z.pow_add_r by lia.
      assert (64 <= 2 ^ (2 * Z.of_nat ka)) by (change 64 with (2 ^ 6); apply pow2_le; lia). change (2 ^ 5) with 32. lia. }
    assert (H2 : 1021 ^ n <= 2 ^ (10 * n)).
    { rewrite Z.pow_mul_r by lia. change (2 ^ 10) with 1024. apply Z.pow_le_mono_l. lia. }
    assert (H3 : 0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
    assert (H4 : 0 < 1021 ^ n) by (apply Z.pow_pos_nonneg; lia).
    assert (H5 : 0 < cqK ka) by (unfold cqK, uK; assert (0 < 4 ^ Z.of_nat ka) by (apply Z.pow_pos_nonneg; lia); lia).
    replace (2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)) with (2 ^ 11 * 2 ^ (2 * Z.of_nat ka + 5) * 2 ^ (10 * n) * 2 ^ e)
      by (rewrite <- !Z.pow_add_r by lia; f_equal; ring).
    apply Z.mul_le_mono_nonneg_r; [lia|].
    apply Z.mul_le_mono_nonneg; [| |lia|exact H2].
    - apply Z.mul_nonneg_nonneg; lia.
    - apply Z.mul_le_mono_nonneg; [lia | change (2 ^ 11) with 2048; lia | lia | exact H1]. }
  assert (HY2 : 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e) <= 2 ^ (p - 5)).
  { apply pow2_le; [lia|]. unfold e, n in *. lia. }
  rewrite !p2_pow.
  set (w := 2 ^ (p - 5)) in *.
  assert (Hw1 : 1 <= w) by (unfold w; change 1 with (2 ^ 0); apply pow2_le; lia).
  assert (PW : forall c, 0 <= c -> 2 ^ (p + c) = 2 ^ (c + 5) * w).
  { intros c Hc. unfold w. rewrite <- Z.pow_add_r by lia. f_equal. ring. }
  assert (E1 : 2 ^ (4 * p + 9) = 2 ^ 29 * (w * w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by lia. f_equal. ring. }
  assert (E2 : 2 ^ (4 * p + 7) = 2 ^ 27 * (w * w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by lia. f_equal. ring. }
  assert (E3 : 2 ^ (3 * p + 7) = 2 ^ 22 * (w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by lia. f_equal. ring. }
  assert (E4 : 2 ^ (2 * p + 5) = 2 ^ 15 * (w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by lia. f_equal. ring. }
  rewrite E1, E2, E3, E4, (PW 3), (PW 2) by lia.
  set (Y := Yq ka i j) in *. assert (HYw : Y <= w) by lia. assert (HY0 : 0 <= Y) by lia.
  assert (Hu0 : 0 <= uK ka) by (rewrite (uK_l ka ltac:(lia)); lia).
  change (2 ^ 29) with 536870912. change (2 ^ 27) with 134217728. change (2 ^ 22) with 4194304. change (2 ^ 15) with 32768.
  change (2 ^ (3 + 5)) with 256. change (2 ^ (2 + 5)) with 128.
  assert (W2 : w * 1 <= w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (W3 : w * w * 1 <= w * w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (W4 : w * w * w * 1 <= w * w * w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  set (B := 15 * (4194304 * (w * w * w)) + 3 * (32768 * (w * w)) - 128 * w).
  assert (HB0 : 0 <= B) by (unfold B; lia).
  assert (HYB : Y * B <= w * B) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (EwB : w * B = 62914560 * (w * w * w * w) + 98304 * (w * w * w) - 128 * (w * w)) by (unfold B; ring).
  lia.
Qed.
End K.
