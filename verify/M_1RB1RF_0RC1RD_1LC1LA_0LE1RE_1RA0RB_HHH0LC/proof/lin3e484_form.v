From L3 Require Import e26_to_e485_digits e83_to_e89_tokj e89_arr_to_arr e89_to_e701_range.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3b1_jump lin3e35_kap lin3e36_ar lin3e36_res.
Import lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_ar lin3e36_res lin3e83_law lin3e89_dig lin3e89_arr lin3e89_e83.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition price_at ka i :=
 29*Z.of_N (GK ka i)+2*dZK ka-3*pZ ka-11.
Definition room_at ka i :=
 2*Z.of_N (GK ka i)+6*pZ ka+30+8*Z.of_N (LpN (P0K ka)).
Definition fee15 ka i :=
 22*(fZ ka*fZ ka)-30*(fZ ka*price_at ka i)+90*pZ ka+98.
Theorem all_indices ka i : (3<=ka)%nat ->
 fee15 ka i=sArr45 ka i+15*pK ka-15*Z.of_nat ka-135 /\
 5*(57*Z.of_N (GK ka i)+3*dZK ka+2*fZ ka+21*pZ ka+103-3*eXK ka)=
    nArr15 ka i-15*dE ka /\
 15*(room_at ka i+2)=tgArr15 ka i.
Proof.
 intro Hk. unfold fee15,price_at,room_at,sArr45,nArr15,tgArr15,
   fZ,dZK,wZ,eXK,dE.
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
  rewrite !p2_split by (clear - EP Eu He Hp e p;lia). rewrite !Z.pow_add_r by (clear - EP Eu He Hp e p;lia).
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
