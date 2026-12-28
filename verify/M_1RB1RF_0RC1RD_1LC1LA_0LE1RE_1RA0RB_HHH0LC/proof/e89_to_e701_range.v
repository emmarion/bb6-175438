(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle e12_to_e12_place e21_to_e196_balance e35_to_e702_origin e78_to_e89_e83 e83_to_e105_model
 e89_to_e493_accept e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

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
  pose proof (lin3e15_inst.e9_cross (PK ka) ltac:(unfold PK; lia) Gs sf nf (N.of_nat g) l rr Hsf) as X. rewrite Er' in X. specialize (X HC).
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
  set (x := rho a) in *. set (g := gZ ka a) in *. set (l := Z.of_N (lK ka)) in *.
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
  set (x := rho a) in *. set (g := gZ ka a) in *. set (l := Z.of_N (lK ka)) in *.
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

Module lin3e92_climb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_res
 lin3e9_unit lin3e9_inv lin3e83_law lin3e89_dig lin3e89_arr lin3e35_cst lin3e89_pop lin3e89_e83 lin3e89_tokj lin3e89_climb lin3e92_crossz.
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
End lin3e92_climb.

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

Module lin3e701_range.
Import lin3e35_kap lin3e92_inv.
Definition deficit ka i j := 12*Z.of_nat (PK ka)+16+4*remT ka i j.
End lin3e701_range.
