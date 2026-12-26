From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d27_death lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_res lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e83_law lin3e89_dig lin3e89_arr lin3e35_cst lin3e89_pop lin3e89_e83 lin3e89_tokj lin3e89_climb lin3e92_crossz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
