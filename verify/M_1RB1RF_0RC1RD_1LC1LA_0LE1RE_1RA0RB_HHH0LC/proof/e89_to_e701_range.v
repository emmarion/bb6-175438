(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e19_to_e21_chk e26_to_e485_digits e33_to_e115_p10 e35_to_e702_cancel e36_to_e78_old e78_to_e79_pop e83_to_e89_tokj e89_arr_to_arr e92_to_e509_factor
 m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e89_pop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e16_child lin3e35_kap lin3e35_hcr
 lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can lin3e79_pop lin3e89_arr lin3e35_cst lin3r19_jump.
Definition sA (ka a : nat) : Z := sA45 ka a / 45.
Definition nA (ka a : nat) : Z := nA3 ka a / 3.
Definition roomK (ka a : nat) : Z := 2 * gZ ka a + 6 * pZ ka + 30 + 8 * Z.of_N (LpN (P0K ka)).
Lemma usedF_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Z.of_nat (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a))) = 2 * gZ ka a + 9 * pZ ka + 21.
Proof.
  intros Hk Hfit Ha.
  destruct (chk_shift ka a Hk) as [_ E2]. rewrite E2.
  destruct (chunk_top ka nn a Hk Hfit Ha) as [Ec Hr].
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & _).
  set (rho := rk (P0K ka) (dK ka) (G0K ka) a) in *.
  rewrite <- nat_N_Z, <- usedFN_eq.
  rewrite (used_psi (FE (S (P0K ka)) tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)); [| |lia].
  - rewrite N.sub_diag, (psiE_K ka Hk), psiE_cells, Ec. unfold pZ in *. lia.
  - cbn [maxSN]. rewrite LpN_eq. lia.
Qed.
Theorem pop_arr ka nn a l Ktop W0 r0 (R g : nat) Z :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^R *> Z ->
  Z.of_nat R = Z.of_nat g + roomK ka a ->
  lin3w_wipe.CHr (resN l [chk ka (i0K ka + a); chk ka (S (i0K ka + a))]) Ktop W0 r0 -[tm]->+
  cfgR l (Z.to_nat (nA ka a)) (enc (phiO (2 * P0K ka + 3) (Z.to_nat (sA ka a)))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Ha HK HW HR ER.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & Hc & Hsf & Es & En & _).
  destruct (chk_shift ka a Hk) as [E1 E2]. destruct (chk_shift ka (S a) Hk) as [E3 E4].
  replace (i0K ka + S a)%nat with (S (i0K ka + a)) in E3, E4 by lia.
  pose proof (U16_K ka Hk) as EU. unfold lin3e16_turn.U16 in EU. pose proof (hu_K ka Hk) as HU0. unfold lin3e16_turn.U16 in HU0.
  pose proof (usedF_top ka nn a Hk Hfit Ha) as EUs. pose proof (cOv_K ka Hk) as EcOv.
  set (U := (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + 4)%Z) in *.
  set (G2 := (g + Z.to_nat U)%nat).
  assert (HC : lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S (i0K ka + a))))
                 (N.of_nat (3 * rkA ka (i0K ka + a) + fst (chk ka (i0K ka + a)) + 2)) ct =
               Some ((2 * P0K ka + 3)%nat, sf, 4%nat, inc, 4%nat)).
  { rewrite E2, E4, E1. cbn [fst]. exact Hc. }
  assert (HZ : rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a)) + lin3m2_ahalf.cOv (S (P0K ka)) + (4 + G2))) *> Z).
  { rewrite HR. f_equal. f_equal. unfold roomK in ER. unfold G2. rewrite EcOv. unfold pZ in *. lia. }
  destruct (pop_pair ka nn (i0K ka + a) ct _ sf 4 inc 4 l Ktop W0 r0 G2 g Z Hk Hfit ltac:(lia) HK HW HC Hsf
              ltac:(unfold G2; fold U; lia) ltac:(unfold G2; fold U; lia) HZ) as [_ Run].
  replace (Z.to_nat (nA ka a)) with (N.to_nat inc + (3 + fst (chk ka (S (i0K ka + a)))))%nat.
  2:{ unfold nA. rewrite <- En, Z.mul_comm, Z.div_mul by lia. rewrite E3. cbn [fst]. lia. }
  replace (Z.to_nat (sA ka a)) with (N.to_nat sf).
  2:{ unfold sA. rewrite <- Es, Z.mul_comm, Z.div_mul by lia. lia. }
  exact Run.
Qed.
End lin3e89_pop.

Module lin3e89_e83.
Import lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e83_law lin3e89_dig lin3e89_arr.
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
  rewrite !p2_split by (clear - EP Eu He Hp e i p;lia). rewrite !Z.pow_add_r by (clear - EP Eu He Hp e p;lia).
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
End lin3e89_e83.

Module lin3e89_climb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn
 lin3e16_res lin3e13_turn lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e83_law lin3e89_dig lin3e89_arr lin3e35_cst lin3e89_pop lin3e89_e83
 lin3e89_tokj.
Definition bA15 (ka a : nat) : Z := 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) + 90 * pZ ka + 98.
Lemma KR_val ka : (3 <= ka)%nat -> KR (PK ka) = KRv ka.
Proof.
  intro Hk. rewrite (KR_K ka Hk). unfold KRv. rewrite p2_pow.
  pose proof (pow_L (PK ka)) as E. replace (Z.of_nat (2 * PK ka + 3)) with (4 * pK ka + 7) in E by (unfold PK, pK; lia).
  replace (4 * pK ka + 9) with (4 * pK ka + 7 + 2) by ring. rewrite Z.pow_add_r by (unfold pK; lia). rewrite E.
  change (2 ^ 2) with 4. unfold PK, pK. lia.
Qed.
Theorem arr_vals ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  exists sf nf : N, sA ka a = Z.of_N sf /\ nA ka a = Z.of_N nf /\ (sf <= 2 * LpN (S (PK ka)))%N /\
    15 * Z.of_N (bOf (S (PK ka)) sf) = bA15 ka a /\ Z.of_N (6 + 3 * sf + nf) = tok1 ka (i0K ka + a).
Proof.
  intros Hk Hfit Ha.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & _ & Hsf & Es & En & Epsi). cbv zeta in Hsf, Es, En, Epsi.
  destruct (arr_vals_e83 ka nn a Hk Hfit Ha) as (_ & _ & A3 & _).
  assert (EPK : (2 * P0K ka + 3)%nat = S (PK ka)) by (unfold PK; lia). rewrite EPK in Hsf, Epsi.
  set (nb := lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a)) in *.
  assert (S1 : sA ka a = Z.of_N sf) by (unfold sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (N1 : nA ka a = Z.of_N (inc + 3 + N.of_nat nb)) by (unfold nA; rewrite <- En, Z.mul_comm, Z.div_mul by lia; lia).
  exists sf, (inc + 3 + N.of_nat nb)%N. split; [exact S1|]. split; [exact N1|]. split; [exact Hsf|]. split.
  - rewrite (lin3e16_turn.bOf_psi _ _ Hsf), uE_zero, (cQ_K ka Hk), (psiO_K ka Hk).
    unfold bA15. change (Z.of_nat 0) with 0. change (Z.of_nat 4) with 4.
    replace (Z.of_nat (S (PK ka))) with (2 * pZ ka + 3) by (unfold PK, pZ; lia). lia.
  - rewrite <- A3, S1, N1. lia.
Qed.
Theorem climb_cross ka nn a l Ke W0 r0 X0 Xs (g : nat) (r' : Z) :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka a ->
  15 * r' = 15 * Z.of_nat g - bA15 ka a ->
  let Gs := map (fun X => (X - 2)%N) Xs in
  CrossZ (PK ka) r' Gs ->
  exists Bs s' n' Ge,
    map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
      tok1 ka (i0K ka + a) :: map (fun r => KR (PK ka) + 6 - 3 * r) (removelast (trR (KR (PK ka)) r' (map gz Gs))) /\
    (s' <= 2 * LpN (S (PK ka)))%N /\
    Z.of_N Ge - Z.of_N (bOf (S (PK ka)) s') = rAt (KR (PK ka)) r' (map gz Gs) /\
    lin3w_wipe.CHr (resN l [chk ka (i0K ka + a); chk ka (S (i0K ka + a))]) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
    cfgR (ls l (btoks Bs)) (N.to_nat n') (enc (phiO (S (PK ka)) (N.to_nat s')))
         (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros Hk Hfit Ha HK HW HX EX Er Gs HC.
  destruct (arr_vals ka nn a Hk Hfit Ha) as (sf & nf & Es1 & En1 & Hsf & Eb & Et).
  set (rr := [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
  assert (HR : rs (tl0 (lin3w_episodes.fw (Ke ++ btoks (rev (X0 :: Xs))) W0)) r0 = [S0]^^(N.to_nat (X0 - 2)) *> trailR Gs rr).
  { apply e13_trail; assumption. }
  assert (HX0 : (2 <= X0)%N) by (inversion HX; assumption).
  assert (HKe : Forall (le 2) (Ke ++ btoks (rev (X0 :: Xs)))).
  { apply Forall_app. split; [exact HK|]. apply btoks_ge2. apply Forall_rev. exact HX. }
  pose proof (pop_arr ka nn a l _ W0 r0 (N.to_nat (X0 - 2)) g (trailR Gs rr) Hk Hfit Ha HKe HW HR ltac:(lia)) as Run.
  rewrite Es1, En1 in Run. replace (2 * P0K ka + 3)%nat with (S (PK ka)) in Run by (unfold PK; lia).
  assert (Er' : Z.of_N (N.of_nat g) - Z.of_N (bOf (S (PK ka)) sf) = r') by lia.
  pose proof (e9_cross (PK ka) ltac:(unfold PK; lia) Gs sf nf (N.of_nat g) l rr Hsf) as X. rewrite Er' in X. specialize (X HC).
  destruct (crossSt (PK ka) sf nf (N.of_nat g) Gs) as [[[Bs s'] n'] Ge]. destruct X as (Hs' & HRm & HB & Run2).
  exists Bs, s', n', Ge. split.
  { rewrite HB, Et. f_equal. rewrite (KU_K ka Hk), <- (KR_K ka Hk). reflexivity. }
  split; [exact Hs'|]. split; [exact HRm|].
  eapply progress_evstep_trans; [exact Run|].
  rewrite Nat2N.id in Run2.
  replace (Z.to_nat (Z.of_N nf)) with (N.to_nat nf) by lia. replace (Z.to_nat (Z.of_N sf)) with (N.to_nat sf) by lia.
  exact Run2.
Qed.
Lemma gz_map (f : nat -> Z) : forall Xs js, Forall (fun X => (2 <= X)%N) Xs -> map Z.of_N Xs = map f js ->
  map gz (map (fun X => (X - 2)%N) Xs) = map (fun k => f k - 6) js.
Proof.
  induction Xs as [|X Xs IH]; intros [|j js] HX E; try discriminate; [reflexivity|].
  inversion HX as [|? ? H2 HX']; subst. cbn [map] in *. injection E as E1 E2. f_equal; [unfold gz; lia | apply IH; assumption].
Qed.
Lemma trR_split K Gs r : trR K r Gs = removelast (trR K r Gs) ++ [rAt K r Gs].
Proof. rewrite <- (trR_last K Gs r). apply app_removelast_last. apply trR_ne. Qed.
Theorem climb_tokJ ka nn a l Ke W0 r0 X0 Xs (m g : nat) (r' : Z) :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 4 <= nn)%nat ->
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  Z.of_N X0 = tok1 ka (i0K ka + a) -> map Z.of_N Xs = map (tokJ ka (i0K ka + a)) (seq 2 m) ->
  (2 * m <= i0K ka + a)%nat ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  15 * r' = 15 * Z.of_nat g - bA15 ka (a + 2) ->
  CrossZ (PK ka) r' (map (fun X => (X - 2)%N) Xs) ->
  let i := (i0K ka + (a + 2))%nat in
  KR (PK ka) + 6 - 3 * r' = tokJ ka i 2 /\
  exists Bs s' n' Ge,
    map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] = tok1 ka i :: map (tokJ ka i) (seq 2 m) /\
    (s' <= 2 * LpN (S (PK ka)))%N /\
    KR (PK ka) + 6 - 3 * (Z.of_N Ge - Z.of_N (bOf (S (PK ka)) s')) = tokJ ka i (2 + m) /\
    lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
    cfgR (ls l (btoks Bs)) (N.to_nat n') (enc (phiO (S (PK ka)) (N.to_nat s')))
         (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros Hk Hfit Ha HK HW HX EX0 EXs Hm EX Er HC i.
  assert (Ei : i = S (S (i0K ka + a))) by (unfold i; lia).
  assert (E2 : KR (PK ka) + 6 - 3 * r' = tokJ ka i 2).
  { destruct (arr_cert ka nn a Hk Hfit ltac:(lia)) as (_ & sf & inc & _ & _ & Es & En & _). cbv zeta in Es, En.
    destruct (arr_vals_e83 ka nn a Hk Hfit ltac:(lia)) as (_ & _ & A3 & _).
    assert (Es1 : sA ka a = Z.of_N sf) by (unfold sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
    assert (En1 : nA ka a = Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a))) by (unfold nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
    destruct (arr_e83 ka a Hk) as (B1 & B2 & _). destruct (arr_e83 ka (a + 2) Hk) as (C1 & _ & C3).
    fold i in C1, C3. pose proof (tok2_alg ka (i0K ka + a) ltac:(lia)) as T2. rewrite <- Ei in T2.
    rewrite (KR_val ka Hk). unfold bA15 in Er. unfold sA45 in C1. unfold eXK, dE in *. unfold pK in T2. unfold pZ in *. lia. }
  split; [exact E2|].
  destruct (climb_cross ka nn (a + 2) l Ke W0 r0 X0 Xs g r' Hk Hfit ltac:(lia) HK HW HX EX Er HC) as (Bs & s' & n' & Ge & HB & Hs' & HRm & Run).
  fold i in HB, Run.
  assert (HXs : Forall (fun X => (2 <= X)%N) Xs) by (inversion HX; assumption).
  rewrite (gz_map _ _ _ HXs EXs) in HB, HRm.
  pose proof (trail_law ka i (KR (PK ka)) m 2 r' (le_n 2) ltac:(unfold i; lia) E2) as TL.
  replace (i - 2)%nat with (i0K ka + a)%nat in TL by (unfold i; lia).
  rewrite trR_split, map_app, seq_S, map_app in TL. cbn [map] in TL. apply app_inj_tail in TL as [TL1 TL2].
  exists Bs, s', n', Ge. split; [rewrite HB, TL1; reflexivity|]. split; [exact Hs'|]. split; [rewrite HRm; exact TL2 | exact Run].
Qed.
Lemma placeB_K ka s G (g' : nat) : (3 <= ka)%nat -> (s <= 2 * LpN (S (PK ka)))%N ->
  Z.of_N G = Z.of_N (bOf (S (PK ka)) s) + (8 * Z.of_N (LpN (PK ka)) - 3 * Z.of_nat (PK ka) - 4) + Z.of_nat g' ->
  placeB (PK ka) s G = Some (N.of_nat g').
Proof.
  intros Hk Hs E. unfold placeB.
  assert (Hb : (bOf (S (PK ka)) s <= G)%N) by (pose proof (LpN_lin (PK ka)); unfold PK in *; lia).
  rewrite (proj2 (N.leb_le _ _) Hs), (proj2 (N.leb_le _ _) Hb). cbn [andb]. cbv zeta.
  rewrite (UoP_K ka Hk), (KdP_K ka Hk).
  assert (Ey : Z.of_N (G - bOf (S (PK ka)) s) - (6 * Z.of_N (LpN (PK ka)) - 6) - (2 * Z.of_N (LpN (PK ka)) - 3 * Z.of_nat (PK ka) + 2) = Z.of_nat g') by lia.
  rewrite Ey. rewrite (proj2 (Z.leb_le _ _)) by lia. f_equal. lia.
Qed.
End lin3e89_climb.

Module lin3e92_inv.
Import Lia Individual62 ES_v3 lin3b1_jump lin3e16_child lin3e19_cert lin3e35_kap lin3e36_deb List Arith NArith ZArith Bool lin3e35_hcr lin3e36_res
 lin3e21_res lin3e36_resK lin3e16_turn lin3e9_unit lin3e9_inv lin3e83_law lin3e89_dig lin3e89_arr lin3e35_cst lin3e89_pop lin3e89_e83 lin3e89_tokj
 lin3e89_climb lin3e35_wok lin3e92_wok lin3e92_crossz lin3e18_geo lin3e18_inv lin3e26_step lin3e36_ar Znumtheory Zpow_facts ListNotations.
Local Open Scope Z_scope.
Section K.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Local Notation P0 := (P0K ka).
Local Notation kc := (kcK ka).
Local Notation c1 := (c1Z (P0K ka) (dK ka) (kcK ka)).
Local Notation kp := (kpZ (P0K ka) (kcK ka)).
Local Notation rho a := (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) a)).
Lemma rho_cf a : (a + 2 <= nn)%nat -> 3 * rho a = 2 * gZ ka a + kc + 2 * pZ ka + 2.
Proof. intro Ha. exact (proj1 (pair_facts ka nn a Hk Hfit Ha)). Qed.
Lemma tok1_45 a : (a + 2 <= nn)%nat -> 45 * (tok1 ka (i0K ka + a) - 6) = 3 * sA45 ka a + 15 * nA3 ka a.
Proof.
  intro Ha. destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & _ & _ & Es & En & _). cbv zeta in Es, En.
  destruct (arr_vals_e83 ka nn a Hk Hfit Ha) as (_ & _ & A3 & _).
  assert (Es1 : lin3e89_pop.sA ka a = Z.of_N sf) by (unfold lin3e89_pop.sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (En1 : lin3e89_pop.nA ka a = Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a)))
    by (unfold lin3e89_pop.nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
  lia.
Qed.
Lemma FF_W : FF P0 = 4 * (wZ ka * wZ ka).
Proof. unfold FF. rewrite <- (fZ_pow ka Hk). reflexivity. Qed.
Lemma W_pow : 2 ^ Z.of_nat (PbK ka) = wZ ka.
Proof. unfold wZ. symmetry. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem L30_tok a : (a + 2 <= nn)%nat -> L30 P0 c1 kp kc (rho a) = 30 * (tok1 ka (i0K ka + a) - 6).
Proof.
  intro Ha. pose proof (tok1_45 a Ha) as T. pose proof (rho_cf a Ha) as R.
  enough (E : 3 * L30 P0 c1 kp kc (rho a) = 2 * (3 * sA45 ka a + 15 * nA3 ka a)) by lia.
  unfold L30, PO30, CD15, kpZ, sA45, nA3, KzK, fZ, dZK. rewrite (c1Z_K ka Hk), FF_W, W_pow, (dZ ka Hk). unfold dz.
  assert (EP : Z.of_nat P0 = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; lia).
  unfold pZ in *. fold (wZ ka). rewrite EP in *.
  set (x := rho a) in *. set (g := gZ ka a) in *. set (W := wZ ka) in *. set (l := Z.of_N (lK ka)) in *.
  assert (Ekc : kc = 3 * x - 2 * g - 2 * (23 * l + 4) - 2) by lia. rewrite Ekc.
  replace (Z.of_nat (S P0)) with (23 * l + 4 + 1) by lia. ring.
Qed.
Theorem tok2_first a : (a + 4 <= nn)%nat ->
  5 * tokJ ka (i0K ka + (a + 2)) 2 =
  5 * (KR (PK ka) + 6) - 15 * (tok1 ka (i0K ka + a) - 2 - roomK ka (a + 2)) + bA15 ka (a + 2).
Proof.
  intro Ha. set (i := (i0K ka + (a + 2))%nat).
  assert (Ei : i = S (S (i0K ka + a))) by (unfold i; lia).
  destruct (arr_cert ka nn a Hk Hfit ltac:(lia)) as (_ & sf & inc & _ & _ & Es & En & _). cbv zeta in Es, En.
  destruct (arr_vals_e83 ka nn a Hk Hfit ltac:(lia)) as (_ & _ & A3 & _).
  assert (Es1 : sA ka a = Z.of_N sf) by (unfold sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (En1 : nA ka a = Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a))) by (unfold nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
  destruct (arr_e83 ka a Hk) as (B1 & B2 & _). destruct (arr_e83 ka (a + 2) Hk) as (C1 & _ & C3).
  fold i in C1, C3. pose proof (tok2_alg ka (i0K ka + a) ltac:(lia)) as T2. rewrite <- Ei in T2.
  rewrite (KR_val ka Hk). unfold bA15. unfold sA45 in C1. unfold eXK, dE in *. unfold pK in T2. unfold pZ in *. lia.
Qed.
Lemma gZ_2 a : gZ ka (a + 2) = 256 * gZ ka a + 17 * dZK ka.
Proof.
  unfold gZ, dZK. replace (i0K ka + (a + 2))%nat with (i0K ka + a + 2)%nat by lia.
  rewrite <- (gk_GK ka Hk (i0K ka + a) 2). cbn [gk]. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 16) with 16. lia.
Qed.
Theorem R30_tok a : (a + 4 <= nn)%nat ->
  R30 P0 c1 kp kc (debc P0) (rho a) = 10 * (KR (PK ka) + 6 - tokJ ka (i0K ka + (a + 2)) 2).
Proof.
  intro Ha. pose proof (tok2_first a Ha) as T2. pose proof (L30_tok a ltac:(lia)) as L. pose proof (rho_cf a ltac:(lia)) as R.
  pose proof (gZ_2 a) as G2.
  enough (E : R30 P0 c1 kp kc (debc P0) (rho a) = 30 * (tok1 ka (i0K ka + a) - 2 - roomK ka (a + 2)) - 2 * bA15 ka (a + 2)) by lia.
  clear T2. rewrite (debc_K ka Hk). unfold R30. rewrite L. unfold KK, PO30, CD15, kpZ. cbv zeta.
  pose proof (psiO_K ka Hk) as EO. pose proof (cQ_K ka Hk) as EQ. unfold PK in EO, EQ.
  rewrite EO, EQ. rewrite (psiE_K ka Hk), (cOv_K ka Hk), (U16_K ka Hk), uE_zero.
  unfold bA15, roomK, KzK. rewrite G2. unfold fZ, dZK.
  assert (EL : 3 * Z.of_N (LpN P0) + 1 = wZ ka * wZ ka).
  { unfold wZ. rewrite <- (WWZ ka Hk). symmetry. apply pow4_L. }
  rewrite <- EL. rewrite (c1Z_K ka Hk), W_pow, (dZ ka Hk). unfold dz. fold (wZ ka).
  assert (HF : FF P0 = 4 * (3 * Z.of_N (LpN P0) + 1)) by (rewrite FF_W, EL; reflexivity).
  rewrite HF.
  assert (EP : Z.of_nat P0 = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; lia).
  unfold pZ in *.
  replace (Z.of_nat (S (2 * P0 + 2))) with (2 * Z.of_nat P0 + 3) by lia.
  replace (Z.of_nat (S P0)) with (Z.of_nat P0 + 1) by lia.
  rewrite EP in *. change (Z.of_nat 0) with 0. change (Z.of_nat 4) with 4.
  set (x := rho a) in *. set (g := gZ ka a) in *. set (W := wZ ka) in *. set (l := Z.of_N (lK ka)) in *.
  set (L0 := Z.of_N (LpN P0)) in *.
  assert (Ekc : kc = 3 * x - 2 * g - 2 * (23 * l + 4) - 2) by lia. rewrite Ekc.
  ring.
Qed.
Definition valOKh (i j : nat) : Prop := 2 * Z.of_nat (hK ka) + 2 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Definition expOK (i j : nat) : Prop := 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Definition remT (i j : nat) : Z := (KR (PK ka) + 6 - tokJ ka i j) / 3.
Definition rzC (i n : nat) : list Z := map (remT i) (seq 2 n).
Lemma valOKh_exp i j : valOKh i j -> expOK i j.
Proof. unfold valOKh, expOK. lia. Qed.
Lemma valOKh_valOK i j : valOKh i j -> valOK ka i j.
Proof. unfold valOKh, valOK. pose proof (hS_hK ka). lia. Qed.
Theorem tok_div3 i j : (2 <= j)%nat -> expOK i j -> 3 * remT i j = KR (PK ka) + 6 - tokJ ka i j.
Proof.
  intros Hj He. unfold remT.
  enough (D : (3 | KR (PK ka) + 6 - tokJ ka i j)).
  { destruct D as [q Eq]. rewrite Eq, Z.div_mul by lia. ring. }
  destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  assert (E3 : exists Y3, Yq ka i j = 3 * Y3).
  { unfold Yq. eexists. replace 1479 with (3 * 493) by reflexivity. rewrite <- !Z.mul_assoc. reflexivity. }
  destruct E3 as [Y3 E3]. rewrite (KR_val ka Hk), (tokJ_5 ka i j z Ez). rewrite <- Ez, E3. unfold KRv.
  rewrite (uK_l ka ltac:(lia)).
  exists (Y3 * Bq ka - 6 * pK ka - p2 (pK ka + 3) - 64 * Z.of_N (lK ka) - (2 * Y3 - 3 * z - 2) - 37).
  set (q := Y3 * Bq ka). replace (3 * Y3 * Bq ka) with (3 * q) by (unfold q; ring). lia.
Qed.
Theorem vv_tok i j : (2 <= j)%nat -> expOK i j -> vv (crK ka) (remT i j) = 17 * Yq ka i j * (5 * Bq ka - 1).
Proof.
  intros Hj He. pose proof (tok_div3 i j Hj He) as E.
  destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  rewrite (KR_val ka Hk), (tokJ_5 ka i j z Ez) in E. unfold KRv in E. unfold vv, crK. rewrite Ez.
  rewrite (uK_l ka ltac:(lia)) in E. rewrite (lK_Z ka ltac:(lia)).
  assert (EW : p2 (pK ka + 3) = 4 * 2 ^ Z.of_nat (PbK ka)).
  { rewrite p2_pow. unfold pK, PbK. replace (Z.of_nat (S (P0K ka))) with (Z.of_nat (P0K ka) + 1) by lia.
    replace (Z.of_nat (P0K ka) + 3) with (2 + (Z.of_nat (P0K ka) + 1)) by ring. rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
  rewrite EW in E. rewrite (pK_l ka) in E.
  set (q := (5 * z + 2) * Bq ka) in *. replace (17 * (5 * z + 2) * (5 * Bq ka - 1)) with (85 * q - 17 * (5 * z + 2)) by (unfold q; ring).
  lia.
Qed.
Theorem tok_resH i j : (2 <= j)%nat -> valOKh i j -> (mZ (hK ka) | tokJ ka i j - (KRv ka + 6 - 3 * clK ka)).
Proof.
  intros Hj Hv. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as Hp.
  assert (Hh : (hK ka <= ka + 5)%nat) by (unfold hK; destruct (Nat.odd ka); lia).
  destruct (Yq_form ka i j Hj (valOKh_exp i j Hv)) as (z & Ez & _).
  apply (Gauss _ 5); [|apply mZ_rp5].
  replace (5 * (tokJ ka i j - (KRv ka + 6 - 3 * clK ka)))
    with (15 * 2 ^ (pK ka + 3) + (- (5 * Bq ka - 1)) * Yq ka i j + (15 * clK ka - 107 + 1010 * 4 ^ Z.of_nat ka)).
  2:{ rewrite (tokJ_5 ka i j z Ez), Ez. unfold KRv. rewrite !p2_pow. fold (uK ka). rewrite (pK_l ka), (uK_l ka ltac:(lia)). ring. }
  apply Z.divide_add_r; [apply Z.divide_add_r|].
  - apply Z.divide_mul_r. apply mZ_div2. lia.
  - apply Z.divide_mul_r. unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. exact Hv.
  - apply Z.mod_divide; [pose proof (mZ_pos (hK ka)); lia|]. apply clK_15. exact Hk.
Qed.
Lemma remT_resH i j : (2 <= j)%nat -> valOKh i j -> remT i j mod mZ (hK ka) = clK ka.
Proof.
  intros Hj Hv. pose proof (tok_resH i j Hj Hv) as D. pose proof (tok_div3 i j Hj (valOKh_exp i j Hv)) as E.
  rewrite (KR_val ka Hk) in E.
  apply div_mod_eq; [apply mZ_pos| |unfold clK; apply Z.mod_mod; pose proof (mZ_pos (hK ka)); lia].
  apply (Gauss _ 3); [|apply mZ_rp3].
  replace (3 * (remT i j - clK ka)) with (- (tokJ ka i j - (KRv ka + 6 - 3 * clK ka))) by lia.
  apply Z.divide_opp_r. exact D.
Qed.
Lemma remT_range i j : (2 <= j)%nat -> expOK i j -> capK ka <= tokJ ka i j -> RangeZ (PK ka) (remT i j).
Proof.
  intros Hj He Hc. apply (rem_range ka Hk (remT i j) (tokJ ka i j)); [pose proof (tok_div3 i j Hj He); lia | exact Hc |].
  apply (tok_ub ka Hk); assumption.
Qed.
Lemma Yq_pos i j : (2 <= j)%nat -> expOK i j -> 0 < Yq ka i j.
Proof. intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). lia. Qed.
Lemma geo_seq i : forall n j, (2 <= j)%nat -> (forall j', (j <= j' < j + n)%nat -> expOK i j') -> Geo (crK ka) (map (remT i) (seq j n)).
Proof.
  induction n as [|n IH]; intros j Hj He; [exact I|].
  cbn [seq map Geo]. split; [|apply IH; [lia | intros j' Hj'; apply He; lia]].
  destruct n as [|n]; [exact I|]. cbn [seq map].
  rewrite (vv_tok i j Hj (He j ltac:(lia))), (vv_tok i (S j) ltac:(lia) (He (S j) ltac:(lia))).
  pose proof (Yq_step ka i j Hj ltac:(pose proof (He (S j) ltac:(lia)) as H; unfold expOK in H; lia)) as St.
  replace (256 * (17 * Yq ka i (S j) * (5 * Bq ka - 1))) with (17 * (256 * Yq ka i (S j)) * (5 * Bq ka - 1)) by ring.
  rewrite St. ring.
Qed.
Theorem trG_closed i n : (1 <= n)%nat -> valOKh i (n + 1) -> capK ka <= tokJ ka i (n + 1) ->
  TrG (PK ka) (hK ka) (clK ka) (crK ka) (rzC i n).
Proof.
  intros Hn Hv Hc. unfold rzC.
  assert (Hi : (2 * (n + 1) + 1 <= i)%nat) by (apply (valOK_i ka Hk i (n + 1)); [lia | apply valOKh_valOK; exact Hv]).
  assert (Hvj : forall j, (2 <= j <= n + 1)%nat -> valOKh i j) by (intros j Hj; unfold valOKh in *; lia).
  assert (Hcj : forall j, (2 <= j <= n + 1)%nat -> capK ka <= tokJ ka i j).
  { intros j Hj. pose proof (tokJ_anti ka i j (n + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  repeat split.
  - apply Forall_forall. intros r Hr. apply in_map_iff in Hr as (j & <- & Hj). apply in_seq in Hj. apply remT_resH; [lia | apply Hvj; lia].
  - apply Forall_forall. intros r Hr. apply in_map_iff in Hr as (j & <- & Hj). apply in_seq in Hj.
    apply remT_range; [lia | apply valOKh_exp, Hvj; lia | apply Hcj; lia].
  - apply geo_seq; [lia|]. intros j Hj. apply valOKh_exp, Hvj. lia.
  - apply Forall_forall. intros r Hr. apply in_map_iff in Hr as (j & <- & Hj). apply in_seq in Hj.
    rewrite vv_tok by (try lia; apply valOKh_exp, Hvj; lia).
    pose proof (Yq_pos i j ltac:(lia) (valOKh_exp i j (Hvj j ltac:(lia)))). pose proof (Bq_pos ka).
    apply Z.mul_nonneg_nonneg; lia.
Qed.
Lemma fB_remT i j : (2 <= j)%nat -> expOK i j -> 0 <= tokJ ka i j -> Z.of_N (fB P0 (remT i j)) = tokJ ka i j.
Proof.
  intros Hj He H0. unfold fB. pose proof (tok_div3 i j Hj He) as E. replace (2 * P0K ka + 2)%nat with (PK ka) by reflexivity.
  rewrite Z2N.id by lia. lia.
Qed.
Lemma blocks_closed i n : (1 <= n)%nat -> valOKh i (n + 1) -> capK ka <= tokJ ka i (n + 1) ->
  map Z.of_N (map (fB P0) (rzC i n)) = map (tokJ ka i) (seq 2 n).
Proof.
  intros Hn Hv Hc. unfold rzC. rewrite !map_map. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  assert (Hi : (2 * (n + 1) + 1 <= i)%nat) by (apply (valOK_i ka Hk i (n + 1)); [lia | apply valOKh_valOK; exact Hv]).
  pose proof (tokJ_anti ka i j (n + 1) ltac:(lia) ltac:(lia) ltac:(lia)). pose proof (capK_big ka Hk).
  apply fB_remT; [lia | unfold valOKh, expOK in *; lia | lia].
Qed.
Lemma Yq_next i j : (2 <= j)%nat -> expOK i j -> Yq ka (i + 2) (S j) = 1021 * Yq ka i j.
Proof.
  intros Hj He. unfold expOK in He. set (t := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)).
  assert (Ht : 0 <= t) by (unfold t; lia).
  rewrite (Yq_Y0 ka i j t Hj Ht) by (unfold t; lia).
  rewrite (Yq_Y0 ka (i + 2) (S j) t ltac:(lia) Ht) by (unfold t; lia).
  replace (S j - 2)%nat with (S (j - 2)) by lia. apply Y0_m. exact Ht.
Qed.
Theorem cap26_closed i j : (2 <= j)%nat -> expOK i j ->
  (1021 * vv (crK ka) (remT i j) <= 255 * (AP (PK ka) + 1) + crK ka <-> capK ka <= tokJ ka (i + 2) (S j)).
Proof.
  intros Hj He.
  assert (He2 : expOK (i + 2) (S j)) by (unfold expOK in *; lia).
  pose proof (vv_tok i j Hj He) as V1. pose proof (vv_tok (i + 2) (S j) ltac:(lia) He2) as V2.
  rewrite (Yq_next i j Hj He) in V2.
  assert (EV : 1021 * vv (crK ka) (remT i j) = vv (crK ka) (remT (i + 2) (S j))) by (rewrite V1, V2; ring).
  rewrite EV. pose proof (tok_div3 (i + 2) (S j) ltac:(lia) He2) as D.
  rewrite (capK_L ka Hk). pose proof (KR_K ka Hk) as EK. pose proof (AP_K ka Hk) as EA. unfold vv. lia.
Qed.
End K.
End lin3e92_inv.

Module lin3e115_e2.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e89_climb Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Section E2.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P := (PK ka).
Let HP : (1 <= P)%nat. Proof. unfold PK. lia. Qed.
Lemma tok1_ge a : (a + 2 <= nn)%nat -> (6 <= Z.to_N (tok1 ka (i0K ka + a)))%N.
Proof. intro Ha. destruct (arr_vals ka nn a Hk Hfit Ha) as (sf & nf & _ & _ & _ & _ & Et). lia. Qed.
End E2.
End lin3e115_e2.

Module lin3e92_climb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d27_death lin3e35_kap lin3e35_hcr lin3e36_res
 lin3e21_res lin3e78_old lin3e36_resK lin3e16_res lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e83_law lin3e89_dig lin3e89_arr lin3e35_cst
 lin3e89_pop lin3e89_e83 lin3e89_tokj lin3e89_climb lin3e92_crossz.
Lemma trR_snoc K : forall A r g, trR K r (A ++ [g]) = trR K r A ++ [g + 4 * rAt K r A - K].
Proof. induction A as [|x A IH]; intros r g; cbn [app trR rAt]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rAt_snoc K : forall A r g, rAt K r (A ++ [g]) = g + 4 * rAt K r A - K.
Proof. induction A as [|x A IH]; intros r g; cbn [app rAt]; [reflexivity|]. apply IH. Qed.
Theorem first_rem ka nn a X0 (g : nat) (r' : Z) :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 4 <= nn)%nat ->
  Z.of_N X0 = tok1 ka (i0K ka + a) ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  15 * r' = 15 * Z.of_nat g - bA15 ka (a + 2) ->
  KR (PK ka) + 6 - 3 * r' = tokJ ka (i0K ka + (a + 2)) 2.
Proof.
  intros Hk Hfit Ha EX0 EX Er. set (i := (i0K ka + (a + 2))%nat).
  assert (Ei : i = S (S (i0K ka + a))) by (unfold i; lia).
  destruct (arr_cert ka nn a Hk Hfit ltac:(lia)) as (_ & sf & inc & _ & _ & Es & En & _). cbv zeta in Es, En.
  destruct (arr_vals_e83 ka nn a Hk Hfit ltac:(lia)) as (_ & _ & A3 & _).
  assert (Es1 : sA ka a = Z.of_N sf) by (unfold sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (En1 : nA ka a = Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a))) by (unfold nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
  destruct (arr_e83 ka a Hk) as (B1 & B2 & _). destruct (arr_e83 ka (a + 2) Hk) as (C1 & _ & C3).
  fold i in C1, C3. pose proof (tok2_alg ka (i0K ka + a) ltac:(lia)) as T2. rewrite <- Ei in T2.
  rewrite (KR_val ka Hk). unfold bA15 in Er. unfold sA45 in C1. unfold eXK, dE in *. unfold pK in T2. unfold pZ in *. lia.
Qed.
Theorem climb_tokJ_reg ka nn a l Ke W0 r0 X0 Xs (m g : nat) (r' : Z) :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 4 <= nn)%nat ->
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  Z.of_N X0 = tok1 ka (i0K ka + a) -> map Z.of_N Xs = map (tokJ ka (i0K ka + a)) (seq 2 m) ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  15 * r' = 15 * Z.of_nat g - bA15 ka (a + 2) ->
  let i := (i0K ka + (a + 2))%nat in
  ((1 <= m)%nat -> valOK ka i (m + 1) /\ capK ka <= tokJ ka i (m + 1)) ->
  KR (PK ka) + 6 - 3 * r' = tokJ ka i 2 /\
  exists Bs s' n' Ge,
    map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] = tok1 ka i :: map (tokJ ka i) (seq 2 m) /\
    (s' <= 2 * LpN (S (PK ka)))%N /\
    KR (PK ka) + 6 - 3 * (Z.of_N Ge - Z.of_N (bOf (S (PK ka)) s')) = tokJ ka i (2 + m) /\
    lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
    cfgR (ls l (btoks Bs)) (N.to_nat n') (enc (phiO (S (PK ka)) (N.to_nat s')))
         (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros Hk Hfit Ha HK HW HX EX0 EXs EX Er i Hreg.
  pose proof (first_rem ka nn a X0 g r' Hk Hfit Ha EX0 EX Er) as E2. fold i in E2.
  assert (Hm : (2 * m <= i0K ka + a)%nat).
  { destruct m as [|m]; [lia|]. destruct (Hreg ltac:(lia)) as [Hv _].
    pose proof (valOK_i ka Hk i (S m + 1) ltac:(lia) Hv). unfold i in *. lia. }
  assert (HC : CrossZ (PK ka) r' (map (fun X => (X - 2)%N) Xs)).
  { apply (crossZ_reg ka Hk i m Xs r'); [replace (i - 2)%nat with (i0K ka + a)%nat by (unfold i; lia); exact EXs | exact E2 | exact Hreg]. }
  exact (climb_tokJ ka nn a l Ke W0 r0 X0 Xs m g r' Hk Hfit Ha HK HW HX EX0 EXs Hm EX Er HC).
Qed.
Theorem climb_last ka nn a l Ke W0 r0 X0 Xs Xl (m g : nat) (r' : Z) :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 4 <= nn)%nat ->
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  Z.of_N X0 = tok1 ka (i0K ka + a) -> map Z.of_N Xs = map (tokJ ka (i0K ka + a)) (seq 2 m) -> (4098 <= Xl)%N ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  15 * r' = 15 * Z.of_nat g - bA15 ka (a + 2) ->
  let i := (i0K ka + (a + 2))%nat in
  valOK ka i (2 + m) -> capK ka <= tokJ ka i (2 + m) ->
  exists Bs s' n' Ge,
    map Z.of_N (rev Bs) = tok1 ka i :: map (tokJ ka i) (seq 2 m) /\
    Z.of_N (6 + 3 * s' + n') = tokJ ka i (2 + m) /\
    (s' <= 2 * LpN (S (PK ka)))%N /\
    3 * (Z.of_N Ge - Z.of_N (bOf (S (PK ka)) s')) = 3 * Z.of_N Xl + KR (PK ka) + 6 - 4 * tokJ ka i (2 + m) /\
    lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) (Ke ++ btoks (rev (X0 :: Xs ++ [Xl]))) W0 r0 -[tm]->+
    cfgR (ls l (btoks Bs)) (N.to_nat n') (enc (phiO (S (PK ka)) (N.to_nat s')))
         (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros Hk Hfit Ha HK HW HX EX0 EXs HXl EX Er i Hv Hc.
  pose proof (first_rem ka nn a X0 g r' Hk Hfit Ha EX0 EX Er) as E2. fold i in E2.
  assert (Ei2 : (i - 2)%nat = (i0K ka + a)%nat) by (unfold i; lia).
  assert (HC : CrossZ (PK ka) r' (map (fun X => (X - 2)%N) (Xs ++ [Xl]))).
  { apply (crossZ_last ka Hk i m 2 Xs Xl r' (le_n 2)); [rewrite Ei2; exact EXs | exact HXl | exact E2 | exact Hv | exact Hc]. }
  assert (HXs : Forall (fun X => (2 <= X)%N) Xs) by (inversion HX; assumption).
  assert (HX' : Forall (fun X => (2 <= X)%N) (X0 :: Xs ++ [Xl])).
  { inversion HX; subst. constructor; [assumption|]. apply Forall_app. split; [assumption|]. constructor; [lia | constructor]. }
  destruct (climb_cross ka nn (a + 2) l Ke W0 r0 X0 (Xs ++ [Xl]) g r' Hk Hfit ltac:(lia) HK HW HX' EX Er HC) as (Bs & s' & n' & Ge & HB & Hs' & HRm & Run).
  fold i in HB, Run.
  assert (EG : map gz (map (fun X => (X - 2)%N) (Xs ++ [Xl])) = map (fun k => tokJ ka (i0K ka + a) k - 6) (seq 2 m) ++ [Z.of_N Xl - 6]).
  { rewrite !map_app. rewrite (gz_map _ _ _ HXs EXs). cbn [map]. f_equal. f_equal. unfold gz. lia. }
  rewrite EG in HB, HRm. rewrite trR_snoc, removelast_last in HB. rewrite rAt_snoc in HRm.
  pose proof (valOK_i ka Hk i (2 + m) ltac:(lia) Hv) as Hi.
  pose proof (trail_law ka i (KR (PK ka)) m 2 r' (le_n 2) ltac:(lia) E2) as TL. rewrite Ei2 in TL.
  rewrite TL in HB. rewrite seq_S, map_app in HB. cbn [map] in HB.
  change (tok1 ka i :: map (tokJ ka i) (seq 2 m) ++ [tokJ ka i (2 + m)]) with ((tok1 ka i :: map (tokJ ka i) (seq 2 m)) ++ [tokJ ka i (2 + m)]) in HB.
  apply app_inj_tail in HB as [HB1 HB2].
  assert (ER : KR (PK ka) + 6 - 3 * rAt (KR (PK ka)) r' (map (fun k => tokJ ka (i0K ka + a) k - 6) (seq 2 m)) = tokJ ka i (2 + m)).
  { rewrite trR_split, map_app, seq_S, map_app in TL. cbn [map] in TL. apply app_inj_tail in TL as [_ TL2]. exact TL2. }
  exists Bs, s', n', Ge. split; [exact HB1|]. split; [exact HB2|]. split; [exact Hs'|]. split; [lia | exact Run].
Qed.
Theorem place_last ka nn a l Ke W0 r0 X0 Xs Xl (m g gp : nat) (r' : Z) :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 4 <= nn)%nat ->
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  Z.of_N X0 = tok1 ka (i0K ka + a) -> map Z.of_N Xs = map (tokJ ka (i0K ka + a)) (seq 2 m) -> (4098 <= Xl)%N ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  15 * r' = 15 * Z.of_nat g - bA15 ka (a + 2) ->
  let i := (i0K ka + (a + 2))%nat in
  valOK ka i (2 + m) -> capK ka <= tokJ ka i (2 + m) ->
  3 * Z.of_nat gp = 3 * Z.of_N Xl + 14 - 4 * tokJ ka i (2 + m) ->
  exists (Bs : list N) (t : N),
    map Z.of_N (rev Bs) = tok1 ka i :: map (tokJ ka i) (seq 2 m) /\ Z.of_N t = tokJ ka i (2 + m) /\
    lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) (Ke ++ btoks (rev (X0 :: Xs ++ [Xl]))) W0 r0 -[tm]->+
    ls (ls l (btoks Bs)) [2; N.to_nat t]%nat {{C}}>
      [S1] *> [S0]^^(6 * Lp (PK ka) + 2) *>
      trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^gp *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros Hk Hfit Ha HK HW HX EX0 EXs HXl EX Er i Hv Hc Egp.
  destruct (climb_last ka nn a l Ke W0 r0 X0 Xs Xl m g r' Hk Hfit Ha HK HW HX EX0 EXs HXl EX Er Hv Hc)
    as (Bs & s' & n' & Ge & HB & Ht & Hs' & HRm & Run). fold i in HB, Ht, HRm, Run.
  exists Bs, (6 + 3 * s' + n')%N. split; [exact HB|]. split; [exact Ht|].
  eapply progress_trans; [exact Run|].
  assert (HPl : placeB (PK ka) s' Ge = Some (N.of_nat gp)).
  { apply (placeB_K ka s' Ge gp Hk Hs'). rewrite (KR_K ka Hk) in HRm. lia. }
  pose proof (e12_placeB (PK ka) s' n' Ge (N.of_nat gp) (ls l (btoks Bs)) ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0)
                ltac:(unfold PK; lia) HPl) as Pl.
  rewrite Nat2N.id in Pl.
  replace (N.to_nat (6 + 3 * s' + n')) with (6 + 3 * N.to_nat s' + N.to_nat n')%nat by lia.
  exact Pl.
Qed.
End lin3e92_climb.

Module lin3e452_exit.
Import lin3e12_place lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e35_size lin3e37_lean lin3r_rules lin3r_round lin3t_round lin3k_phi
 lin3d25_train lin3d27_death lin3e13_turn lin3e19_cert lin3e35_kap lin3e35_cst lin3e36_deb lin3e35_hcr lin3e36_res lin3e21_res lin3e9_unit
 lin3c3_marker lin3b1_jump lin3e19_cycle lin3e16_turn lin3e89_climb.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation P := (PK ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Definition plain_return l (X:N) (g:nat) Z :=
 ls l [2%nat;N.to_nat X] {{C}}>
 [S1] *> [S0]^^(6*Lp P+2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z).
Theorem direct_place k0 j Wa rhoa na Wb rhob nb l xm x0 X0 Ktop r0 Z g :
 ResOK P0 c1 kp kc k0 j xm x0 [(Wa,rhoa,na,Wb,rhob,nb)] ->
 (2<=X0)%N -> 30*(Z.of_N X0-6)=L30 P0 c1 kp kc x0 ->
 R30 P0 c1 kp kc (debc P0) x0=30*(UKKv ka+Z.of_nat g) ->
 Forall (le 2) Ktop ->
 rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0=[S0]^^(N.to_nat (X0-2)) *> Z ->
 exists X, (2<=X)%N /\ 30*(Z.of_N X-6)=L30 P0 c1 kp kc (Z.of_nat rhoa) /\
 lin3w_wipe.CHr (resL (resL l nb Wb) na Wa) Ktop [Tp] r0 -[tm]->+ plain_return l X g Z.
Proof.
 intros (Ca & Cb & Erb & Era & _ & A & B & Win & _) HX EL G F R.
 destruct (e19_cert P0 (hK ka) (clK ka) c1 kp kc (hl_K ka K) (crK ka)
   (res_K ka K) ltac:(pose proof (P0_ge ka K);lia) (debB_K ka K)
   k0 j _ _ _ _ _ _ Ca Cb Erb A B Win) as (ct & s & n & Ch & S1).
 destruct (arrival30 P0 c1 kp kc (debc P0) _ _ _ _ _ _ _ _ _ _ Ca Cb Erb Ch S1)
   as (_ & O & L).
 destruct Ca as (Wa0 & H & _ & E). destruct Cb as (Wb0 & _).
 set (d:=Z.of_N X0-2-4-Z.of_nat (usedF (FE (S P0) tE) rhoa rhoa)-
   Z.of_nat (lin3m2_ahalf.cOv (S P0))-Z.of_nat (debc P0)-U16 P0).
 pose proof (r0_30 P0 c1 kp kc (debc P0) x0 rhoa s (Z.of_N X0) d Era H E EL O S1 eq_refl) as D.
 change (30*(d-Z.of_N (bOf (S P) s))=R30 P0 c1 kp kc (debc P0) x0) in D. rewrite G in D.
 assert (U:UKKv ka=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact (UK_K ka K).
 assert (Pos:0<=d) by (clear -D U;pose proof (LpN_lin P);unfold PK in *;lia).
 pose proof (placeB_K ka s (Z.to_N d) g K S1 ltac:(lia)) as Pl.
 set (g2:=Z.to_nat (d+U16 P0)).
 assert (Y:0<=U16 P0) by exact (hu_K ka K).
 rewrite <- (Nat2N.id rhob) in Wb0.
 destruct (e16_turn P0 Wa rhoa na Wb (N.of_nat rhob) (N.of_nat (3*rhoa+na+2)) nb ct
    (S P) s 4 n (debc P0) l [] Ktop [Tp] r0 g2 (N.to_nat (Z.to_N d)) Z F eq_refl Wa0 Wb0 H
    (Nat2N.id _) Ch S1) as (_ & _ & _ & Go).
 - change (U16 P0<=Z.of_nat g2). unfold g2. lia.
 - change (Z.of_nat (N.to_nat (Z.to_N d))=Z.of_nat g2-U16 P0). unfold g2. lia.
 - rewrite R. f_equal. f_equal. unfold g2,d in *. lia.
 - set (nn:=(n+3+N.of_nat nb)%N).
   pose proof (e12_placeB P s nn _ _ l Z ltac:(unfold PK;lia) Pl) as Step.
   replace (N.to_nat nn) with (N.to_nat n+(3+nb))%nat in Step by (unfold nn;lia).
   rewrite Nat2N.id in Step. exists (6+3*s+nn)%N.
   split;[lia|]. split;[unfold nn;lia|]. unfold plain_return.
   replace (N.to_nat (6+3*s+nn)) with (6+3*N.to_nat s+(N.to_nat n+(3+nb)))%nat by (unfold nn;lia).
   exact (progress_trans _ _ _ _ Go Step).
Qed.
End EndPair.
End lin3e452_exit.

Module lin3e701_range.
Import lin3e35_kap lin3e92_inv.
Definition deficit ka i j := 12*Z.of_nat (PK ka)+16+4*remT ka i j.
End lin3e701_range.
