From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e13_turn lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e83_law lin3e89_dig lin3e89_arr lin3e35_cst lin3e89_pop lin3e89_e83 lin3e89_tokj.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
