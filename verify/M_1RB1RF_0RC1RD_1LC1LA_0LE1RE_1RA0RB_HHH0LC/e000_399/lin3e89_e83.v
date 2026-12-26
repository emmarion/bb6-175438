From L3 Require lin3e21_res lin3e89_pop.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require Import lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e83_law lin3e89_dig lin3e89_arr.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition dE (ka : nat) : Z := eAK ka + eBK ka - 13.
Lemma dE_low ka : (3 <= ka <= 6)%nat -> dE ka = 0.
Proof. intro H. do 3 (destruct ka as [|ka]; [lia|]). do 4 (destruct ka as [|ka]; [reflexivity|]). lia. Qed.
Lemma dE_even ka : (3 <= ka)%nat -> Nat.even ka = true -> dE ka = 0.
Proof.
  intros H Ev. do 3 (destruct ka as [|ka]; [lia|]). do 5 (destruct ka as [|ka]; [first [reflexivity | discriminate]|]).
  unfold dE, eAK, eBK. rewrite Ev. reflexivity.
Qed.
Lemma dE_odd ka : (7 <= ka)%nat -> Nat.even ka = false -> dE ka = -3.
Proof.
  intros H Ev. do 7 (destruct ka as [|ka]; [lia|]). destruct ka as [|ka]; [reflexivity|].
  unfold dE, eAK, eBK. rewrite Ev. reflexivity.
Qed.
Lemma p2_split x c : 0 <= x -> 0 <= c -> p2 (x + c) = 2 ^ x * 2 ^ c.
Proof. intros. rewrite p2_pow, Z.pow_add_r by lia. reflexivity. Qed.
Theorem arr_e83 ka a : (3 <= ka)%nat ->
  sA45 ka a = sArr45 ka (i0K ka + a) + 15 * dE ka /\
  5 * nA3 ka a = nArr15 ka (i0K ka + a) - 15 * dE ka /\
  15 * (lin3e89_pop.roomK ka a + 2) = tgArr15 ka (i0K ka + a).
Proof.
  intro Hk. set (i := (i0K ka + a)%nat).
  unfold sA45, nA3, lin3e89_pop.roomK, sArr45, nArr15, tgArr15, KzK, fZ, gZ, dZK, wZ, eXK, dE. fold i.
  rewrite (GKZ ka Hk), (dZ ka Hk). unfold Gz, dz, cz, cqK, lin3e83_law.uK, pK, pZ. cbv zeta.
  assert (EP : Z.of_nat (P0K ka) = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; lia).
  assert (Eu : 4 ^ Z.of_nat ka = 3 * Z.of_N (lK ka) + 1) by (apply lK_Z; lia).
  assert (EW : Z.of_N (WK ka) = 2 ^ (Z.of_nat (P0K ka) + 1)).
  { rewrite N2Z.inj_pow, nat_N_Z. unfold PbK. f_equal. lia. }
  assert (EE : Z.of_N (16 ^ N.of_nat i) = 2 ^ (4 * Z.of_nat i)).
  { rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 16) with (2 ^ 4). rewrite <- Z.pow_mul_r by lia. reflexivity. }
  assert (EA : 5 * Z.of_N (Ai i) + 1 = Z.of_N (16 ^ N.of_nat i)) by (pose proof (Ai_5 i); lia).
  assert (EL : 3 * Z.of_N (LpN (P0K ka)) + 1 = Z.of_N (WK ka) * Z.of_N (WK ka)).
  { rewrite <- (WWZ ka Hk). symmetry. apply pow4_L. }
  set (p := Z.of_nat (P0K ka)) in *. set (e := 4 * Z.of_nat i) in *.
  assert (Hp : 0 <= p) by (unfold p; lia). assert (He : 0 <= e) by (unfold e; lia).
  replace (4 * p + 9) with ((p + 1) + ((p + 1) + ((p + 1) + ((p + 1) + 5)))) by ring.
  replace (3 * p + 9 + e) with ((p + 1) + ((p + 1) + ((p + 1) + (e + 6)))) by ring.
  replace (3 * p + 7) with ((p + 1) + ((p + 1) + ((p + 1) + 4))) by ring.
  replace (2 * p + 7 + e) with ((p + 1) + ((p + 1) + (e + 5))) by ring.
  replace (2 * p + 9) with ((p + 1) + ((p + 1) + 7)) by ring.
  replace (2 * p + 5) with ((p + 1) + ((p + 1) + 3)) by ring.
  replace (p + 4 + e) with ((p + 1) + (e + 3)) by ring.
  replace (p + 4) with ((p + 1) + 3) by ring.
  replace (p + 5 + e) with ((p + 1) + (e + 4)) by ring.
  replace (p + 3) with ((p + 1) + 2) by ring.
  rewrite !p2_split by lia. rewrite !Z.pow_add_r by lia.
  rewrite Z.pow_add_r in EW by lia. rewrite <- EW, <- EE. rewrite Eu.
  set (W := Z.of_N (WK ka)) in *. set (E := Z.of_N (16 ^ N.of_nat i)) in *. set (l := Z.of_N (lK ka)) in *.
  set (A := Z.of_N (Ai i)) in *. set (L := Z.of_N (LpN (P0K ka))) in *.
  change (2 ^ 2) with 4. change (2 ^ 3) with 8. change (2 ^ 4) with 16. change (2 ^ 5) with 32. change (2 ^ 6) with 64. change (2 ^ 7) with 128.
  rewrite EP. rewrite <- EA.
  split; [ring|]. split; [ring|].
  assert (EL3 : 15 * (8 * L) = 40 * (W * W) - 40) by lia.
  transitivity (15 * (2 * (2 * (348 + 120 * (3 * l + 1)) * W * (5 * A + 1) - 2 * W + (348 + 120 * (3 * l + 1)) * A - 29 * l + 61) + 6 * (23 * l + 4) + 30 + 2) + (40 * (W * W) - 40)).
  - rewrite <- EL3. ring.
  - ring.
Qed.
Lemma dE_cases ka : (3 <= ka)%nat -> dE ka = 0 \/ dE ka = -3.
Proof.
  intro H. destruct (Nat.even ka) eqn:Ev; [left; apply dE_even; assumption|].
  destruct (le_lt_dec ka 6) as [L|L]; [left; apply dE_low; lia | right; apply dE_odd; [lia | exact Ev]].
Qed.
Theorem arr_vals_e83 ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  3 * (lin3e89_pop.sA ka a - sArr ka (i0K ka + a)) = dE ka /\
  lin3e89_pop.nA ka a = nArr ka (i0K ka + a) - dE ka /\
  3 * lin3e89_pop.sA ka a + lin3e89_pop.nA ka a + 6 = tok1 ka (i0K ka + a) /\
  lin3e89_pop.roomK ka a + 2 = tgArr ka (i0K ka + a).
Proof.
  intros Hk Hfit Ha.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & _ & _ & Es & En & _).
  destruct (arr_e83 ka a Hk) as (E1 & E2 & E3).
  set (n := Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a))) in *.
  assert (S1 : lin3e89_pop.sA ka a = Z.of_N sf) by (unfold lin3e89_pop.sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (N1 : lin3e89_pop.nA ka a = n) by (unfold lin3e89_pop.nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
  assert (T1 : tgArr ka (i0K ka + a) = lin3e89_pop.roomK ka a + 2) by (unfold tgArr; rewrite <- E3, Z.mul_comm; apply Z.div_mul; lia).
  unfold tok1.
  destruct (dE_cases ka Hk) as [D|D]; rewrite D in *.
  - assert (S2 : sArr ka (i0K ka + a) = Z.of_N sf).
    { unfold sArr. replace (sArr45 ka (i0K ka + a)) with (Z.of_N sf * 45) by lia. apply Z.div_mul. lia. }
    assert (N2 : nArr ka (i0K ka + a) = n).
    { unfold nArr. replace (nArr15 ka (i0K ka + a)) with (n * 15) by lia. apply Z.div_mul. lia. }
    rewrite S1, N1, S2, N2, T1. repeat split; lia.
  - assert (S2 : sArr ka (i0K ka + a) = Z.of_N sf + 1).
    { unfold sArr. replace (sArr45 ka (i0K ka + a)) with ((Z.of_N sf + 1) * 45) by lia. apply Z.div_mul. lia. }
    assert (N2 : nArr ka (i0K ka + a) = n - 3).
    { unfold nArr. replace (nArr15 ka (i0K ka + a)) with ((n - 3) * 15) by lia. apply Z.div_mul. lia. }
    rewrite S1, N1, S2, N2, T1. repeat split; lia.
Qed.
