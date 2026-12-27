(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d31_to_e16_pi
 d40_to_r20_jumpc e12_to_e40_clsx m1_to_m2_reent r13_to_r13_tlaw s_collision_to_shed.
From L3 Require lin3e11_dom lin3e16_child lin3e18_geo lin3e9_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d0_closure.
Import lin3r_round.
Local Open Scope nat_scope.
Definition enc := lin3k_phi.enc.
Lemma fw_walk L : forall W Y, walk L W = Some Y -> lin3w_episodes.fw L W = Y.
Proof.
  induction L as [|t L IH]; intros W Y H; cbn [walk] in H.
  - inversion H. reflexivity.
  - destruct (andb (2 <=? t) (nz W)); [|discriminate]. unfold lin3w_episodes.fw. cbn [fold_left]. apply IH. exact H.
Qed.
Lemma fw_app K1 K2 W : lin3w_episodes.fw (K1 ++ K2) W = lin3w_episodes.fw K2 (lin3w_episodes.fw K1 W).
Proof. unfold lin3w_episodes.fw. apply fold_left_app. Qed.
End lin3d0_closure.

Module lin3e9_ret.
Import lin3e9_inv.
Definition btoksN (Bs : list N) : list N := flat_map (fun X => [2%N; X]) Bs.
Fixpoint gapsR (Bs : list N) (v : side) : side :=
  match Bs with
  | [] => v
  | X :: Bs' => gapsR Bs' ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v)
  end.
Lemma gapsR_app A : forall B v, gapsR (A ++ B) v = gapsR B (gapsR A v).
Proof. induction A as [|X A IH]; intros B v; [reflexivity|]. cbn [app gapsR]. apply IH. Qed.
Lemma gapsR_trail Xs : forall X0 v,
  gapsR (rev (X0 :: Xs)) v = [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> v).
Proof.
  induction Xs as [|X1 Xs IH]; intros X0 v.
  - reflexivity.
  - change (rev (X0 :: X1 :: Xs)) with (rev (X1 :: Xs) ++ [X0]). rewrite gapsR_app, IH. cbn [gapsR map trailR].
    reflexivity.
Qed.
End lin3e9_ret.

Module lin3e13_turn.
Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3m2_ahalf lin3m1_ucert lin3e9_inv lin3e9_ret.
Local Open Scope nat_scope.
Definition chD (W : list ps) : list nat := 1 :: dg W ++ [0].
Definition chK (W : list ps) : list nat := stk (chD W).
Definition chX (W : list ps) : list rt := enc (2 :: dg W ++ [0]).
Definition resL (l : side) (n : nat) (W : list ps) : side := ls (base l n) (chK W).
Lemma chK_ge2 W : Forall (le 2) (chK W).
Proof.
  unfold chK, stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (y & <- & _). lia.
Qed.
Lemma startsPO'_nz W : lin3w_wipe.startsPO' W = true -> nz W = true.
Proof. destruct W as [|[] W]; cbn; congruence. Qed.
Lemma fw_chunk W V : lin3w_wipe.startsPO' V = true -> lin3w_episodes.fw (chK W) V = chX W ++ tl0 V.
Proof.
  intro HV. apply lin3d0_closure.fw_walk. unfold chK, chX.
  rewrite walk_stk by (try discriminate; apply startsPO'_nz; exact HV). reflexivity.
Qed.
Theorem chunk_walk l n W Ktop W0 r : Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  lin3w_wipe.CHr (resL l n W) Ktop W0 r -[tm]->* cfgR l n (chX W) (rs (tl0 (lin3w_episodes.fw Ktop W0)) r).
Proof.
  intros HK HW.
  assert (E : lin3w_wipe.CHr (resL l n W) Ktop W0 r = lin3w_wipe.CHr (base l n) (Ktop ++ chK W) W0 r).
  { unfold lin3w_wipe.CHr, resL. rewrite lin3s3_ret.ls_app3. reflexivity. }
  rewrite E.
  eapply evstep_trans; [apply lin3w_wipe.walk2_sound; exact HW|].
  rewrite lin3s3_walk.walk2_all by (apply Forall_app; split; [exact HK | apply chK_ge2]).
  cbn [fst snd]. rewrite lin3d0_closure.fw_app, fw_chunk by (apply lin3d38_level0.startsPO'_fw; exact HW).
  unfold cfgR, CHr, lin3w_wipe.CHr. rewrite rs_app. apply evstep_refl.
Qed.
Theorem chunk_round Pb W rho l n r : rnd W = (blk Pb rho, false, true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3 + n) (enc (phiE Pb rho)) r.
Proof.
  intro HR.
  pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as HB. rewrite HR in HB.
  cbn [app addLast] in HB.
  exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
Lemma rs_tl0_rep m R : rs (tl0 (repeat Tp (S m))) R = [S0]^^m *> R.
Proof. cbn [repeat tl0]. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem e13_turnE Pb Wa rhoa na Wb rhob nb l Ktop W0 r0 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> rhoa < Lp Pb ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + g)) *> Z ->
  lin3w_wipe.CHr (resL (resL l nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR l (3 + nb) (enc (phiE Pb rhob)) ([S0]^^(3 * rhoa + na + 2) *> WOv Pb *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr HZ.
  eapply evstep_progress_trans; [apply chunk_walk; assumption|].
  rewrite HZ, zeros_split.
  eapply progress_trans; [exact (chunk_round Pb Wa rhoa _ na _ Ha)|].
  pose proof (bc_ovf_x Pb rhoa (base l nb) (chK Wb) (3 + na) g Z Hr) as R3. cbn [tc Str_app] in R3.
  change (ls (base l nb) (chK Wb)) with (resL l nb Wb) in R3.
  eapply progress_trans; [exact R3|].
  pose proof (chunk_walk l nb Wb [] (repeat Tp (S (3 + (3 * rhoa + (3 + na))))) (WOv Pb *> [S0]^^g *> Z)
                (Forall_nil _) eq_refl) as R4.
  change (lin3w_episodes.fw [] ?x) with x in R4. rewrite rs_tl0_rep in R4.
  eapply evstep_progress_trans; [exact R4|].
  replace (3 + (3 * rhoa + (3 + na))) with (4 + (3 * rhoa + na + 2)) by lia. rewrite zeros_split.
  exact (chunk_round Pb Wb rhob l nb _ Hb).
Qed.
Lemma WOv_D7 Pb X : WOv Pb *> X = D7 (Vpl Pb) (tc tE *> X).
Proof. unfold D7, WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
Theorem e13_turn Pb Wa rhoa na Wb rhob nb P1 sf cE U inc lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> rhoa < Lp Pb ->
  ChildCertU Pb rhob (3 * rhoa + na + 2) P1 sf cE U inc ->
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + (cE + G2))) *> Z ->
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (inc + (3 + nb)) (enc (phiO P1 sf)) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr HC HU Hg HZ.
  eapply progress_trans; [exact (e13_turnE Pb Wa rhoa na Wb rhob nb (ls lb K0) Ktop W0 r0 (cE + G2) Z HK HW Ha Hb Hr HZ)|].
  rewrite WOv_D7.
  exact (HC lb K0 (3 + nb) G2 g Z HU Hg).
Qed.
Theorem walk_blocks Bs : forall W r, lin3w_wipe.startsPO' W = true -> Forall (fun X => (2 <= X)%N) Bs ->
  rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) r = gapsR Bs (rs (tl0 W) r).
Proof.
  induction Bs as [|X Bs IH]; intros W r HW HB; [reflexivity|].
  inversion HB as [|x y HX HB']; subst.
  cbn [btoks flat_map app]. fold (btoks Bs).
  change (lin3w_episodes.fw (2 :: N.to_nat X :: btoks Bs) W)
    with (lin3w_episodes.fw (btoks Bs) (wstep (N.to_nat X) (wstep 2 W))).
  rewrite IH by (try exact HB'; apply lin3w_wipe.startsPO'_wstep; lia).
  cbn [gapsR]. f_equal.
  rewrite lin3s3_ret.rs_tl0_wstep by (try lia; apply lin3w_wipe.startsPO'_wstep; lia).
  rewrite lin3s3_ret.rs_tl0_wstep by (try lia; exact HW).
  replace (N.to_nat X - 2) with (N.to_nat (X - 2)) by lia. reflexivity.
Qed.
Theorem e13_trail Ke X0 Xs W0 r0 : Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  rs (tl0 (lin3w_episodes.fw (Ke ++ btoks (rev (X0 :: Xs))) W0)) r0 =
  [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW HB. rewrite lin3d0_closure.fw_app.
  rewrite walk_blocks by (try (apply lin3d38_level0.startsPO'_fw; exact HW); apply Forall_rev; exact HB).
  apply gapsR_trail.
Qed.
Lemma btoks_ge2 Bs : Forall (fun X => (2 <= X)%N) Bs -> Forall (le 2) (btoks Bs).
Proof.
  induction 1 as [|X Bs HX _ IH]; [constructor|]. cbn [btoks flat_map app]. fold (btoks Bs).
  constructor; [lia|]. constructor; [lia | exact IH].
Qed.
End lin3e13_turn.

Module lin3e11_inv.
Import lin3b1_jump lin3r13_tlaw lin3e8_arith lin3e9_unit lin3e9_inv.
Local Open Scope Z_scope.
Definition gapsOf (P : nat) (rs : list Z) : list N := map (fun r => Z.to_N (KR P + 4 - 3 * r)) rs.
Lemma AP_top P : (1 <= P)%nat -> AP P + 10 <= 2 * 4 ^ Z.of_nat (S P).
Proof. intro HP. rewrite (AP_closed P HP), <- (LpN_Z P). lia. Qed.
Lemma RangeZ_of P r : (1 <= P)%nat -> Z.of_N (RloN P) <= r -> r <= AP P + 1 -> RangeZ P r.
Proof. intros HP H1 H2. pose proof (AP_top P HP). unfold RangeZ. lia. Qed.
Lemma gap_big P r : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> RangeZ P r -> 4100 <= KR P + 4 - 3 * r.
Proof.
  intros HP HL (_ & H1 & _).
  assert (HK : KR P = 3 * AP P + 3 * Z.of_N (scN P) + 32) by (rewrite (KR_KU P HP); reflexivity).
  unfold scN in HK. lia.
Qed.
Lemma gz_gapsOf P rs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  map gz (gapsOf P rs) = map (gOut (KR P)) rs.
Proof.
  intros HP HL H. unfold gapsOf. rewrite map_map. induction H as [|r rs Hr _ IH]; [reflexivity|].
  cbn [map]. rewrite IH. f_equal. pose proof (gap_big P r HP HL Hr). unfold gz, gOut. rewrite Z2N.id by lia. lia.
Qed.
Lemma GapOK_gapsOf P h c rs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  Forall (fun r => r mod mZ h = c) rs -> Forall (GapOK P h c) (gapsOf P rs).
Proof.
  intros HP HL H. unfold gapsOf. induction H as [|r rs Hr _ IH]; intro Hc; [constructor|].
  cbn [map]. constructor; [|apply IH; exact (Forall_inv_tail Hc)].
  pose proof (gap_big P r HP HL Hr) as Hb. split; [lia|]. rewrite Z2N.id by lia.
  replace (KR P + 4 - 3 * r) with (KR P + 6 - 3 * r - 2) by lia. apply block_res. exact (Forall_inv Hc).
Qed.
Lemma Forall_removelast {A} (Q : A -> Prop) l : Forall Q l -> Forall Q (removelast l).
Proof.
  induction 1 as [|x l Hx Hl IH]; [constructor|]. destruct l as [|y l]; [constructor|].
  change (removelast (x :: y :: l)) with (x :: removelast (y :: l)). constructor; assumption.
Qed.
Lemma removelast_length {A} (l : list A) : length (removelast l) = pred (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. destruct l as [|y l]; [reflexivity|].
  change (removelast (x :: y :: l)) with (x :: removelast (y :: l)). cbn [length] in *. rewrite IH. reflexivity.
Qed.
Lemma trR_snoc K l : forall r g, removelast (trR K r (l ++ [g])) = trR K r l.
Proof.
  induction l as [|x l IH]; intros r g; [reflexivity|]. cbn [app trR].
  destruct (trR K (x + 4 * r - K) (l ++ [g])) eqn:E; [exfalso; exact (trR_ne _ _ _ E)|].
  rewrite <- E. change (removelast (r :: trR K (x + 4 * r - K) (l ++ [g]))) with
    (match trR K (x + 4 * r - K) (l ++ [g]) with [] => [] | _ :: _ => r :: removelast (trR K (x + 4 * r - K) (l ++ [g])) end).
  rewrite E. rewrite <- E, IH. reflexivity.
Qed.
End lin3e11_inv.

Module lin3e13_cycle.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3e9_unit lin3e9_inv lin3e11_inv lin3e13_turn.
Lemma gaps_ge2 P rs Xs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  map (fun X => (X - 2)%N) Xs = gapsOf P rs -> Forall (fun X => (2 <= X)%N) Xs.
Proof.
  intros HP HL Hr. revert Xs. induction Hr as [|r rs Hr0 _ IH]; intros Xs E.
  - destruct Xs; [constructor|discriminate].
  - destruct Xs as [|X Xs]; [discriminate|]. cbn [map gapsOf] in E. injection E as E1 E2.
    constructor; [|apply IH; exact E2].
    pose proof (gap_big P r HP HL Hr0) as Hg.
    assert (E3 : (Z.of_N (X - 2) = KR P + 4 - 3 * r)%Z) by (rewrite E1; apply Z2N.id; lia). lia.
Qed.
Theorem e13_turn_chk P0 Wa rhoa na Wb (rho gbc : N) nb ct P1 (sf : N) uf (inc : N) cE lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk (S P0) rhoa, false, true) -> rnd Wb = (blk (S P0) (N.to_nat rho), false, true) ->
  (rhoa < Lp (S P0))%nat -> N.to_nat gbc = (3 * rhoa + na + 2)%nat ->
  lin3m3_child.childChk P0 rho gbc ct = Some (P1, sf, uf, inc, cE) ->
  let U := (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z in
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + cOv (S P0) + (cE + G2))) *> Z ->
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (N.to_nat inc + (3 + nb)) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr Eg HC U HU Hg HZ.
  pose proof (lin3m3_child.childChk_cert P0 rho gbc ct P1 sf uf inc cE HC) as Cert. rewrite Eg in Cert.
  exact (e13_turn (S P0) Wa rhoa na Wb (N.to_nat rho) nb P1 (N.to_nat sf) cE U (N.to_nat inc) lb K0 Ktop W0 r0 G2 g Z
           HK HW Ha Hb Hr Cert HU Hg HZ).
Qed.
End lin3e13_cycle.

Module lin3e16_turn.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e9_unit lin3e13_turn lin3e13_cycle
 lin3e16_child.
Theorem e16_turn P0 Wa rhoa na Wb (rho gbc : N) nb ct P1 (sf : N) uf (inc : N) cEc lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk (S P0) rhoa, false, true) -> rnd Wb = (blk (S P0) (N.to_nat rho), false, true) ->
  (rhoa < Lp (S P0))%nat -> N.to_nat gbc = (3 * rhoa + na + 2)%nat ->
  lin3m3_child.childChk P0 rho gbc ct = Some (P1, sf, uf, inc, cEc) -> (sf <= 2 * LpN P1)%N ->
  let U := (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z in
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + cOv (S P0) + (cEc + G2))) *> Z ->
  P1 = (2 * P0 + 3)%nat /\
  (15 * psi (FO P1 tE) sf =
     22 * FF P0 ^ 2 - 120 * (Z.of_nat P0 + 3) * (FF P0 + 1) - 127
     - 30 * FF P0 * (psi (FE (S P0) tE) rho - Z.of_N gbc) - 15 * (Z.of_nat uf - 4))%Z /\
  (3 * (Z.of_N inc + cO P1 sf) =
     3 * cE (S P0) rho + 3 * Z.of_N gbc + 2 * FF P0 + 12 * Z.of_nat P0 + 43 + 3 * Z.of_nat uf)%Z /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (N.to_nat inc + (3 + nb)) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr Eg HC Hsf U HU Hg HZ.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hsf) as (E1 & E2 & E3).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  exact (e13_turn_chk P0 Wa rhoa na Wb rho gbc nb ct P1 sf uf inc cEc lb K0 Ktop W0 r0 G2 g Z HK HW Ha Hb Hr Eg HC HU Hg HZ).
Qed.
Lemma psi_t1 q s : psi (FO q t1) s = (psi (FO q tE) s - 1)%Z.
Proof. unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. lia. Qed.
Lemma bOf_psi q s : (s <= 2 * LpN q)%N ->
  Z.of_N (bOf q s) = (psi (FO q tE) s - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z.
Proof.
  intro Hs. unfold bOf. pose proof (used_psi (FO q t1) s s (or_intror eq_refl) Hs ltac:(lia)) as E.
  rewrite N.sub_diag, !psi_t1 in E. lia.
Qed.
Lemma usedF_psi Pb rho : (rho < Lp Pb)%nat ->
  Z.of_nat (usedF (FE Pb tE) rho rho) = (psi (FE Pb tE) (N.of_nat rho) - psi (FE Pb tE) 0)%Z.
Proof.
  intro Hr. pose proof (used_psi (FE Pb tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)
                          ltac:(cbn [maxSN]; rewrite LpN_eq; lia) ltac:(lia)) as E.
  rewrite usedFN_eq, N.sub_diag, nat_N_Z in E. exact E.
Qed.
Section Reservoir.
Variable (P0:nat).
Variables (c1 kp kc : Z).
Variable cEc : nat.
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Definition Chunk (W : list ps) (rho n : nat) : Prop :=
  rnd W = (blk Pb rho, false, true) /\ (rho < Lp Pb)%nat /\
  2 * Z.of_nat n = 3 * Z.of_nat rho - kp /\ cE Pb (N.of_nat rho) = kc.
Let F := FF P0.
Definition CD15 : Z := 22 * F ^ 2 - 120 * (Z.of_nat P0 + 3) * (F + 1) - 127.
Definition PO30 (x : Z) : Z := 2 * CD15 - 30 * F * (87 * x + 6 * c1 - 2 * kc + kp - 4).
Definition L30 (x : Z) : Z := PO30 x + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 20 * F + 120 * Z.of_nat P0 + 700.
Definition U16 : Z := lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + 4.
Definition KK : Z := Z.of_nat (cOv Pb) + Z.of_nat cEc + U16 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)).
Definition R30 (x0 : Z) : Z :=
  L30 x0 - 90 * (256 * x0 + 17 * c1) + 30 * kc + 30 * psi (FE Pb tE) 0 - 30 * KK - PO30 (256 * x0 + 17 * c1)
  + 30 * psi (FO (S P) tE) 0.
Lemma R30_aff x0 : R30 x0 = R30 0 + 22185 * (30 * F - 1) * x0.
Proof. unfold R30, L30, PO30. ring. Qed.
Theorem arrival30 Wa rhoa na Wb rhob nb ct P1 sf inc :
  Chunk Wa rhoa na -> Chunk Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (P1, sf, 4%nat, inc, cEc) ->
  (sf <= 2 * LpN P1)%N ->
  P1 = S P /\ 30 * psi (FO (S P) tE) sf = PO30 (Z.of_nat rhoa) /\
  30 * (3 * Z.of_N sf + Z.of_N inc + 3 + Z.of_nat nb) = L30 (Z.of_nat rhoa).
Proof.
  intros (_ & _ & Hna & _) (_ & _ & Hnb & Hcb) Hrb HC Hsf.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hsf) as (E1 & E2 & E3).
  assert (EP : P1 = S P) by (unfold P; lia). clear E1. subst P1. split; [reflexivity|].
  change (Z.of_nat 4) with 4 in E2, E3.
  assert (EpE : psi (FE (S P0) tE) (N.of_nat rhob) = 3 * Z.of_nat rhob - kc).
  { rewrite psiE_cells. fold Pb. rewrite Hcb. lia. }
  assert (Egb : Z.of_N (N.of_nat (3 * rhoa + na + 2)) = 3 * Z.of_nat rhoa + Z.of_nat na + 2) by lia.
  fold Pb in E3. rewrite Hcb in E3.
  remember (psi (FE (S P0) tE) (N.of_nat rhob)) as pE. remember (Z.of_N (N.of_nat (3 * rhoa + na + 2))) as gb.
  set (pO := psi (FO (S P) tE) sf) in *.
  assert (E : 2 * (pE - gb) = 87 * Z.of_nat rhoa + 6 * c1 - 2 * kc + kp - 4) by lia.
  assert (EO : 30 * pO = PO30 (Z.of_nat rhoa)).
  { unfold PO30, CD15. rewrite <- E. replace (30 * pO) with (2 * (15 * pO)) by ring. rewrite E2. unfold F. ring. }
  split; [exact EO|].
  pose proof (psiO_cells (S P) sf) as EC. fold pO in EC. unfold L30. rewrite <- EO. unfold F. lia.
Qed.
Theorem r0_30 x0 rhoa sf (X0 gz : Z) : Z.of_nat rhoa = 256 * x0 + 17 * c1 ->
  (rhoa < Lp Pb)%nat -> cE Pb (N.of_nat rhoa) = kc ->
  30 * (X0 - 6) = L30 x0 -> 30 * psi (FO (S P) tE) sf = PO30 (Z.of_nat rhoa) -> (sf <= 2 * LpN (S P))%N ->
  gz = X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 ->
  30 * (gz - Z.of_N (bOf (S P) sf)) = R30 x0.
Proof.
  intros Hx Hr Hc HX HO Hsf ->. rewrite (bOf_psi _ _ Hsf), (usedF_psi _ _ Hr), psiE_cells, Hc, nat_N_Z.
  unfold R30, KK. rewrite <- Hx, <- HO, <- HX. ring.
Qed.
End Reservoir.
End lin3e16_turn.

Module lin3e16_res.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3r_count lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d31_child lin3r13_psi
 lin3e13_turn lin3e16_pi lin3e16_child List Arith Lia ZArith NArith Bool ListNotations.
Local Open Scope nat_scope.
Theorem e16_pass P (s0 k : N) gc W s K l0 n c R : 1 <= P -> (k <= s0)%N -> (s0 <= 2 * LpN P)%N -> gc <= 3 ->
  enc (phiON P (s0 - k)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 n (enc (phiON P s0))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FO P tE) s0 k) + gc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^c *> R))
  -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE gc) s ++ K ++ [O; 3 + (3 * N.to_nat k + n)])) 2
       (enc (phiO P (2 * Lp P - 2))) (tc tE *> R).
Proof.
  intros HP Hk Hr Hg HY HW Hd.
  destruct (phi_jump_N (FO P tE) s0 k (usedFN (FO P tE) s0 k + N.of_nat gc) l0 n
              (D7 (Vpl (S P)) (tc tE *> [S0]^^c *> R)) (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk
              ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (usedFN (FO P tE) s0 k + N.of_nat gc - usedFN (FO P tE) s0 k)%N with (N.of_nat gc) in Hj by lia.
  rewrite Nat2N.id, HY in Hj.
  replace (N.to_nat (usedFN (FO P tE) s0 k + N.of_nat gc))
    with (N.to_nat (usedFN (FO P tE) s0 k) + gc) in Hj by lia.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Hj)|].
  rewrite (Vpl_head P HP) in Hd |- *.
  pose proof (lin3c2_coll7 (keyE gc) l0 (3 * N.to_nat k + n) W s K _ tE _ tE c R HW Hd) as Hc.
  rewrite keyE_T, keyE_g in Hc by exact Hg. rewrite frozen_ls' in Hc. exact Hc.
Qed.
Lemma pass_chunk l0 m Kp W : Kp = chK W -> ls l0 (Kp ++ [O; m]) = resL l0 m W.
Proof. intros ->. unfold resL. rewrite lin3c9_glue.ls_app. reflexivity. Qed.
Section Loop.
Variables (P c : nat).
Hypothesis HP : 1 <= P.
Hypothesis Hd : dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c).
Let s0 : N := (2 * LpN P - 2)%N.
Definition PassOK (g nch : nat) (Wc : list ps) : Prop :=
  exists (k : N) gc W s K, (k <= s0)%N /\ gc <= 3 /\ g = N.to_nat (usedFN (FO P tE) s0 k) + gc /\
    enc (phiON P (s0 - k)) = Tp :: T1 :: W /\ lin3s_frame.psweep [3] W = Some (2 :: s :: K) /\
    lin3c9_glue.c7toks (keyE gc) s ++ K = chK Wc /\ nch = 3 + (3 * N.to_nat k + 2).
Fixpoint memR (gs : list nat) (R : side) : side :=
  match gs with [] => R | g :: gs' => [S0]^^g *> D7 (Vpl (S P)) ([S0]^^c *> memR gs' R) end.
Fixpoint resN (l : side) (ch : list (nat * list ps)) : side :=
  match ch with [] => l | (n, W) :: ch' => resL (resN l ch') n W end.
Lemma s0_eq : enc (phiON P s0) = enc (phiO P (2 * Lp P - 2)).
Proof.
  unfold s0. rewrite <- lin3d31_orbit.phiO_N. do 2 f_equal. rewrite LpN_eq. pose proof (Lp_pos P). lia.
Qed.
Theorem e16_pass1 g nch Wc l0 R : PassOK g nch Wc ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) ([S0]^^g *> D7 (Vpl (S P)) ([S0]^^c *> R)) -[tm]->+
  cfgR (resL l0 nch Wc) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  intros (k & gc & W & s & K & Hk & Hg & -> & HY & HW & HT & ->).
  pose proof (e16_pass P s0 k gc W s K l0 2 c R HP Hk ltac:(unfold s0; lia) Hg HY HW Hd) as H.
  rewrite s0_eq in H. cbn [tc Str_app] in H. rewrite app_assoc, (pass_chunk _ _ _ _ HT) in H. exact H.
Qed.
Theorem e16_loop : forall (ps : list (nat * (nat * list ps))) l0 R,
  Forall (fun x => PassOK (fst x) (fst (snd x)) (snd (snd x))) ps ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR (map fst ps) R) -[tm]->*
  cfgR (resN l0 (rev (map snd ps))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  induction ps as [|[g [nch Wc]] ps IH]; intros l0 R HF.
  - apply evstep_refl.
  - inversion HF as [|a b H1 H2]; subst. cbn [map fst snd memR rev].
    eapply evstep_trans; [apply progress_evstep, (e16_pass1 g nch Wc l0 _ H1)|].
    eapply evstep_trans; [apply (IH _ R H2)|].
    assert (E : forall A l, resN l (A ++ [(nch, Wc)]) = resN (resL l nch Wc) A).
    { induction A as [|[n W] A IHA]; intro l; [reflexivity|]. cbn [app resN]. rewrite IHA. reflexivity. }
    rewrite E. apply evstep_refl.
Qed.
End Loop.
Lemma Dt_dt d : Dt (d + 2) = dt d.
Proof.
  destruct d as [|k]; [reflexivity|]. unfold Dt, dt.
  replace (S k + 2 =? 2) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (S k + 2 - 3) with k by lia. reflexivity.
Qed.
Lemma dec_stk D : dec (stk D) = enc D.
Proof.
  unfold stk. induction D as [|d D IH]; [reflexivity|].
  cbn [map rev enc]. rewrite dec_app, IH. cbn [dec app]. rewrite Dt_dt. reflexivity.
Qed.
Lemma chX_dec W : chX W = Tp :: dec (chK W).
Proof. unfold chX, chK, chD. rewrite dec_stk. reflexivity. Qed.
Lemma roundT_pos X T Y c : tE1 T -> roundT X T = Some (Y, T, c) -> pos Y = (pos X - Z.of_nat c)%Z /\ rl X + c = rl Y + 3.
Proof.
  intros HT H. assert (HI : iterC 1 X T = Some (Y, T, c + 0)) by (cbn [iterC]; rewrite H; reflexivity).
  destruct (iterC_pos _ _ _ _ _ HT HI) as [Hp _]. apply roundT_cells in H. split; lia.
Qed.
Local Open Scope Z_scope.
Definition CR (P : nat) : Z := 4 ^ Z.of_nat (P + 2) - 12 * Z.of_nat P - 38.
Theorem chunk_value P (s0 k : N) gc W s K Wc rho : (k <= s0)%N -> (s0 <= 2 * LpN P)%N -> (gc <= 3)%nat ->
  enc (phiON P (s0 - k)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3%nat] W = Some (2%nat :: s :: K) ->
  lin3c9_glue.c7toks (keyE gc) s ++ K = chK Wc ->
  rnd Wc = (blk (S P) rho, false, true) -> (rho < Lp (S P))%nat ->
  let g := Z.of_N (usedFN (FO P tE) s0 k) + Z.of_nat gc in
  3 * psi (FE (S P) tE) (N.of_nat rho) = -6 * psi (FO P tE) s0 + 6 * g + 3 * CR P /\
  cE (S P) (N.of_nat rho) = cO P (s0 - k) + 4 + Z.of_nat gc /\
  3 * Z.of_N k = g + cO P s0 - cE (S P) (N.of_nat rho) + 4.
Proof.
  intros Hk Hs Hg HY HW HT HR Hrho g.
  destruct (psweep_eqv (length W) W (le_n _) [3%nat] _ ltac:(constructor; [lia | constructor]) HW) as [HF E1].
  apply Forall_cons_iff in HF as [_ HF]. apply Forall_cons_iff in HF as [Hs2 HK2].
  apply (eqv_pre [Tp]) in E1. cbn [dec app] in E1. change (Dt 3) with [T1] in E1. change (Dt 2) with [T0] in E1.
  rewrite <- app_assoc in E1. cbn [app] in E1.
  destruct (head_tok gc s (Tp :: dec K) Hg Hs2) as (T1' & T2' & _). cbn [app] in T1', T2'.
  rewrite <- dec_app, HT, <- chX_dec in T1', T2'.
  destruct E1 as (A1 & A2 & _).
  assert (PX : pos (Tp :: T1 :: W) = pos (Tp :: dec K ++ Dt s ++ [T0])) by (unfold pos; rewrite A1; reflexivity).
  pose proof (bridge [] Wc tE (Forall_nil _) (or_introl eq_refl)) as HB. rewrite HR in HB. cbn [app addLast] in HB.
  change (enc (2%nat :: dg Wc ++ [0%nat])) with (chX Wc) in HB.
  change (2%nat :: dg (blk (S P) rho) ++ [0%nat]) with (phiE (S P) rho) in HB.
  destruct (roundT_pos _ _ _ _ (or_introl eq_refl) HB) as [RP RC].
  rewrite <- (Nat2N.id rho), lin3d31_orbit.phiE_N in RP, RC.
  pose proof (jumpO_pos P s0 k Hs Hk) as HJ. rewrite HY in HJ.
  pose proof (jump_cells (FO P tE) s0 k (or_introl eq_refl) Hs Hk) as HJC. rewrite !cellsFN_O in HJC.
  pose proof (posO P s0 Hs) as HO.
  pose proof (posE (S P) (N.of_nat rho) ltac:(rewrite LpN_eq; lia)) as HE.
  assert (X4 : 4 ^ Z.of_nat (S (S P)) = 4 ^ Z.of_nat (P + 2)) by (do 2 f_equal; lia).
  unfold CR. rewrite <- X4. unfold cO, cE in *. rewrite HY in *. rewrite (pow4_SZ (S P)) in *.
  split; [|split]; lia.
Qed.
Theorem chunk_kappa P (k : N) gc W s K Wc rho nch : let s0 := (2 * LpN P - 2)%N in
  (k <= s0)%N -> (gc <= 3)%nat ->
  enc (phiON P (s0 - k)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3%nat] W = Some (2%nat :: s :: K) ->
  lin3c9_glue.c7toks (keyE gc) s ++ K = chK Wc ->
  rnd Wc = (blk (S P) rho, false, true) -> (rho < Lp (S P))%nat ->
  nch = (3 + (3 * N.to_nat k + 2))%nat ->
  2 * Z.of_nat nch = 3 * Z.of_nat rho - (3 * cE (S P) (N.of_nat rho) - 12 * Z.of_nat (S P) - 28).
Proof.
  intros s0 Hk Hg HY HW HT HR Hrho ->.
  destruct (chunk_value P s0 k gc W s K Wc rho Hk ltac:(unfold s0; lia) Hg HY HW HT HR Hrho) as (E1 & E2 & E3).
  cbv zeta in E1, E3. rewrite psiE_cells, psiO_cells in E1.
  pose proof (LpN_Z6 P) as HL. pose proof (lin3s7_blk.LpN_pos P) as HL1.
  assert (Es0 : 6 * Z.of_N s0 = 4 * 4 ^ Z.of_nat (S P) - 16) by (unfold s0; lia).
  unfold CR in E1. replace (P + 2)%nat with (S (S P)) in E1 by lia. rewrite (pow4_SZ (S P)) in E1.
  rewrite nat_N_Z in E1. rewrite Nat2Z.inj_succ. lia.
Qed.
Theorem PassOK_Chunk P g nch Wc rho kc : PassOK P g nch Wc ->
  rnd Wc = (blk (S P) rho, false, true) -> (rho < Lp (S P))%nat -> cE (S P) (N.of_nat rho) = kc ->
  lin3e16_turn.Chunk P (3 * kc - 12 * Z.of_nat (S P) - 28) kc Wc rho nch.
Proof.
  intros (k & gc & W & s & K & Hk & Hg & _ & HY & HW & HT & Hn) HR Hrho Hc.
  pose proof (chunk_kappa P k gc W s K Wc rho nch Hk Hg HY HW HT HR Hrho Hn) as E. rewrite Hc in E.
  unfold lin3e16_turn.Chunk. repeat split; assumption.
Qed.
End lin3e16_res.

Module lin3e18_inv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e18_geo.
Local Open Scope Z_scope.
Definition TrG (P h : nat) (c cr : Z) (rs : list Z) : Prop :=
  Forall (fun r => r mod mZ h = c) rs /\ Forall (RangeZ P) rs /\ Geo cr rs /\ Forall (fun r => 0 <= vv cr r) rs.
Lemma Forall_firstn {A} (Q : A -> Prop) l : forall k, Forall Q l -> Forall Q (firstn k l).
Proof.
  induction l as [|x l IH]; intros k H; [destruct k; constructor|]. destruct k as [|k]; [constructor|].
  cbn [firstn]. constructor; [exact (Forall_inv H)|apply IH; exact (Forall_inv_tail H)].
Qed.
Theorem TrG_firstn P h c cr rs k : TrG P h c cr rs -> TrG P h c cr (firstn k rs).
Proof.
  intros (H1 & H2 & H3 & H4). repeat split; [apply Forall_firstn; exact H1|apply Forall_firstn; exact H2|
    apply Geo_firstn; exact H3|apply Forall_firstn; exact H4].
Qed.
Section Next.
Variables (P h : nat) (c cr : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Lemma next_range rs r' : TrG P h c cr rs ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  let l := trR (KR P) r' (map (gOut (KR P)) rs) in
  Geo cr l /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rs (removelast l) /\ 0 <= vv cr r' /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt (KR P) r' (map (gOut (KR P)) rs)) = 1021 * vv cr rl end /\
  (forall k, (k <= length rs)%nat ->
     1021 ^ Z.of_nat (pred k) * vv cr r' <= 256 ^ Z.of_nat (pred k) * (255 * (AP P + 1) + cr) ->
     Forall (RangeZ P) (firstn k l) /\ Forall (fun r => 0 <= vv cr r) (firstn k l)).
Proof.
  intros (Hres & Hrng & Hgeo & Hnn) Hr Hlo l.
  assert (Hv : 0 <= vv cr r').
  { destruct rs as [|r rs0]; [exact Hr|]. pose proof (Forall_inv Hnn) as H0. cbv beta in H0. unfold vv in *. lia. }
  assert (Hr2 : match rs with [] => True | r :: _ => vv cr r' = 256 * vv cr r end).
  { destruct rs as [|r rs0]; [exact I|]. unfold vv. lia. }
  destruct (geo_next (KR P) cr rs r' Hgeo Hr2) as (G1 & G2 & G3). fold l in G1, G2.
  split; [exact G1|]. split; [exact G2|]. split; [exact Hv|]. split; [exact G3|].
  intros k Hk Hcap.
  destruct k as [|k]; [split; constructor|].
  destruct (trR_hd (KR P) (map (gOut (KR P)) rs) r') as [tl Etl]. fold l in Etl.
  assert (Hlen : length l = S (length rs)) by (unfold l; rewrite trR_length, length_map; reflexivity).
  pose proof (Geo_firstn cr l (S k) G1) as G4. rewrite Etl in G4 |- *. cbn [firstn] in G4 |- *.
  assert (Hl2 : length (firstn k tl) = k).
  { apply firstn_length_le. rewrite Etl in Hlen. cbn [length] in Hlen. lia. }
  cbn [pred] in Hcap. rewrite <- Hl2 in Hcap.
  pose proof (geo_range cr r' (firstn k tl) (Z.of_N (RloN P)) (AP P + 1) G4 Hv Hlo Hcap) as R.
  split; eapply Forall_impl; try exact R; intros x Hx; cbv beta in Hx.
  - apply RangeZ_of; [exact HP|lia|lia].
  - lia.
Qed.
Theorem e18_trail_next rs r' : TrG P h c cr rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  1021 ^ Z.of_nat (pred (length rs)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rs)) * (255 * (AP P + 1) + cr) ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  CrossZ P r' Gs /\ TrG P h c cr rs' /\ length rs' = length rs /\
  Forall2 (fun a b => vv cr b = 256 * vv cr a) rs rs' /\
  rAt (KR P) r' (map gz Gs) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt (KR P) r' (map gz Gs)) = 1021 * vv cr rl end.
Proof.
  intros HI Hr' Haff Hlo Hcap Gs rs'.
  pose proof HI as (Hres & Hrng & Hgeo & Hnn).
  assert (EG : map gz Gs = map (gOut (KR P)) rs) by (apply gz_gapsOf; assumption).
  assert (HG : Forall (GapOK P h c) Gs) by (apply GapOK_gapsOf; assumption).
  destruct (next_range rs r' HI Haff Hlo) as (G1 & G2 & Hv & G3 & G4). cbv zeta in *.
  rewrite <- EG in G1, G2, G3, G4. fold rs' in G2.
  assert (Hlen : length (trR (KR P) r' (map gz Gs)) = S (length rs)).
  { rewrite trR_length, EG, length_map. reflexivity. }
  assert (Hlen' : length rs' = length rs) by (unfold rs'; rewrite removelast_length, Hlen; reflexivity).
  assert (Efn : rs' = firstn (length rs) (trR (KR P) r' (map gz Gs))).
  { unfold rs'. rewrite removelast_firstn_len, Hlen. reflexivity. }
  destruct (G4 (length rs) (le_n _) Hcap) as [Hrng' Hnn']. rewrite <- Efn in Hrng', Hnn'.
  assert (Hall : Forall (fun r => r mod mZ h = c) (trR (KR P) r' (map gz Gs))) by (apply res_keep; assumption).
  split; [|split; [|split; [exact Hlen'|split; [exact G2|split; [|exact G3]]]]].
  - apply (inv_cross P h c HW Gs r' Hr' HG). apply RangeAll_trR. exact Hrng'.
  - split; [exact (Forall_removelast _ _ Hall)|]. split; [exact Hrng'|]. split; [|exact Hnn'].
    apply Geo_removelast. exact G1.
  - rewrite <- trR_last. pose proof (lin3e9_inv.trR_ne (KR P) r' (map gz Gs)) as Hne.
    revert Hall Hne. generalize (trR (KR P) r' (map gz Gs)). intros l Hall Hne.
    induction l as [|x l IH]; [contradiction|]. destruct l as [|y l]; [exact (Forall_inv Hall)|].
    change (last (x :: y :: l) 0) with (last (y :: l) 0). apply IH; [exact (Forall_inv_tail Hall)|discriminate].
Qed.
Theorem e18_c2c rs s n G l0 rr : (s <= 2 * LpN (S P))%N ->
  let r' := Z.of_N G - Z.of_N (bOf (S P) s) in
  TrG P h c cr rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  1021 ^ Z.of_nat (pred (length rs)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rs)) * (255 * (AP P + 1) + cr) ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  let '(Bs, s', n', Ge) := crossSt P s n G Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rs' /\ length rs' = length rs /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rs rs' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] = Z.of_N (6 + 3 * s + n) :: map (fun r => KR P + 6 - 3 * r) rs' /\
  (Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl end /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Proof.
  intros Hs r' HI Hr' Haff Hlo Hcap Gs rs'.
  destruct (e18_trail_next rs r' HI Hr' Haff Hlo Hcap) as (HC & HI' & Hlen & HF & Hlast & Hfin).
  pose proof (e9_cross P HP Gs s n G l0 rr Hs HC) as X.
  destruct (crossSt P s n G Gs) as [[[Bs s'] n'] Ge]. destruct X as (Hs' & HR & HB & Run).
  fold r' in HR, HB. split; [exact Hs'|]. split; [exact HI'|]. split; [exact Hlen|]. split; [exact HF|].
  split; [rewrite HB; unfold rs'; f_equal; apply map_ext; intro a; rewrite (KR_KU P HP); reflexivity|].
  rewrite HR. split; [exact Hlast|]. split; [exact Hfin|exact Run].
Qed.
End Next.
End lin3e18_inv.

Module lin3e18_cycle.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3m1_ucert lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_dom lin3e11_inv
 lin3e13_turn lin3e13_cycle lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv.
Section Cycle.
Variables (P h : nat) (c cr : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Theorem e18_cycle13 Pb Wa rhoa na Wb rhob nb sf cE U inc lb K0 Ke W0 r0 G2 g (rz : list Z) X0 Xs :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> (rhoa < Lp Pb)%nat ->
  ChildCertU Pb rhob (3 * rhoa + na + 2) (S P) sf cE U inc ->
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  (2 <= X0)%N -> N.to_nat (X0 - 2) = (4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + (cE + G2)))%nat ->
  map (fun X => (X - 2)%N) Xs = gapsOf P rz ->
  (N.of_nat sf <= 2 * LpN (S P))%N ->
  let r' := (Z.of_nat g - Z.of_N (bOf (S P) (N.of_nat sf)))%Z in
  TrG P h c cr rz -> (r' mod mZ h = c)%Z ->
  match rz with [] => (0 <= vv cr r')%Z | r :: _ => r' = (256 * r + cr)%Z end ->
  (Z.of_N (RloN P) <= r')%Z ->
  (1021 ^ Z.of_nat (pred (length rz)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr))%Z ->
  let Gs := gapsOf P rz in
  let rz' := removelast (trR (KR P) r' (map gz Gs)) in
  let '(Bs, s', n', Ge) := crossSt P (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rz' /\ length rz' = length rz /\ Forall2 (fun a b => vv cr b = 256 * vv cr a)%Z rz rz' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
    Z.of_N (6 + 3 * N.of_nat sf + N.of_nat (inc + (3 + nb))) :: map (fun r => KR P + 6 - 3 * r)%Z rz' /\
  ((Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c)%Z /\
  match rev rz with [] => True | rl :: _ => (vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl)%Z end /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
  cfgR (ls (ls lb K0) (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
       (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW0 Ha Hb Hr HC HU Hg HX0 EX0 EXs Hsf r' HI Hr' Haff Hlo Hcap Gs rz'.
  assert (HXs : Forall (fun X => (2 <= X)%N) Xs).
  { destruct HI as (_ & Hrng & _). exact (gaps_ge2 P rz Xs HP HL Hrng EXs). }
  pose proof (e18_c2c P h c cr HP HL HW rz (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) (ls lb K0)
                ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0) Hsf) as X.
  cbv zeta in X. rewrite nat_N_Z in X. specialize (X HI Hr' Haff Hlo Hcap).
  fold Gs in X. fold r' in X. fold rz' in X.
  destruct (crossSt P (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) Gs) as [[[Bs s'] n'] Ge].
  destruct X as (Hs' & HI' & Hlen & HF & HB & Hres & Hfin & Run).
  split; [exact Hs'|]. split; [exact HI'|]. split; [exact Hlen|]. split; [exact HF|]. split; [exact HB|].
  split; [exact Hres|]. split; [exact Hfin|].
  rewrite !Nat2N.id in Run.
  eapply progress_evstep_trans; [|exact Run].
  apply (e13_turn Pb Wa rhoa na Wb rhob nb (S P) sf cE U inc lb K0 (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 G2 g);
    try assumption.
  - apply Forall_app. split; [exact HK|]. apply btoks_ge2. apply Forall_rev. constructor; assumption.
  - rewrite e13_trail by (try assumption; constructor; assumption).
    rewrite EX0, EXs. reflexivity.
Qed.
End Cycle.
Definition hideP (A : Prop) : Prop := A.
Section Reservoir.
Variables (P0 h : nat) (c : Z).
Variables (c1 kp kc : Z).
Variable cEc : nat.
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Let F := FF P0.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : 30 * cr = 22185 * (30 * F - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc cEc 0.
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Hypothesis HU0 : 0 <= U16 P0.
Theorem e18_cycle Wa rhoa na Wb rhob nb ct sf inc lb K0 Ke W0 r0 (rz : list Z) X0 Xs xm x0 :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  Z.of_nat rhoa = 256 * x0 + 17 * c1 -> x0 = 256 * xm + 17 * c1 ->
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) ->
  (sf <= 2 * LpN (S P))%N ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] ->
  TrG P h c cr rz -> 30 * hd 0 rz = R30 P0 c1 kp kc cEc xm -> 30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0 ->
  Z.of_N (RloN P) <= cr + hd 0 rz ->
  let gz := Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 P0 in
  let r' := gz - Z.of_N (bOf (S P) sf) in
  1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0 rz + cr) + cr)
    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr) ->
  let g := Z.to_nat gz in
  let n0 := (N.to_nat inc + (3 + nb))%nat in
  let Gs := gapsOf P rz in
  let rz' := removelast (trR (KR P) r' (map lin3e9_inv.gz Gs)) in
  r' = 256 * hd 0 rz + cr /\ r' mod mZ h = c /\ hd 0 rz' = r' /\ 30 * r' = R30 P0 c1 kp kc cEc x0 /\
  30 * (Z.of_N (6 + 3 * sf + N.of_nat n0) - 6) = L30 P0 c1 kp kc (Z.of_nat rhoa) /\
  let '(Bs, s', n', Ge) := crossSt P sf (N.of_nat n0) (N.of_nat g) Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rz' /\ length rz' = length rz /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rz rz' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
    Z.of_N (6 + 3 * sf + N.of_nat n0) :: map (fun r => KR P + 6 - 3 * r)%Z rz' /\
  ((Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c)%Z /\
  match rev rz with [] => True | rl :: _ => vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl end /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
  cfgR (ls (ls lb K0) (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
       (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW0 Ca Cb Hrb Hx0 Hxm HC Hsf HX0 EXs Hne HI Hr30 HX30 Hlo gz r' Hcap g n0 Gs rz'.
  apply (fun x : hideP _ => x) in Hcap.
  destruct (arrival30 P0 c1 kp kc cEc Wa rhoa na Wb rhob nb ct (S P) sf inc Ca Cb Hrb HC Hsf) as (_ & EO & EL).
  pose proof Ca as (Ha & Hra & Hna & Hca). pose proof Cb as (Hb & Hrb' & Hnb & Hcb).
  pose proof (r0_30 P0 c1 kp kc cEc x0 rhoa sf (Z.of_N X0) gz Hx0 Hra Hca HX30 EO Hsf eq_refl) as ER. fold r' in ER.
  assert (Er : r' = 256 * hd 0 rz + cr).
  { change (30 * r' = R30 P0 c1 kp kc cEc x0) in ER. rewrite (R30_aff P0 c1 kp kc cEc x0), Hxm in ER. rewrite (R30_aff P0 c1 kp kc cEc xm) in Hr30. fold F in ER, Hr30.
    clearbody r'. clear - ER Hr30 Hcr. revert ER Hr30 Hcr. generalize (R30 P0 c1 kp kc cEc 0) (hd 0 rz) F.
    intros R0 r0 f ER Hr30 Hcr. lia. }
  destruct rz as [|rh rz0] eqn:Erz; [congruence|]. cbn [hd] in *.
  pose proof HI as (Hres0 & Hrng0 & _ & _).
  assert (Hr0 : 0 <= rh) by (apply Forall_inv in Hrng0; destruct Hrng0 as [H1 _]; (clear - H1 Hres P; lia)).
  assert (HL1 : r' mod mZ h = c).
  { rewrite Er. apply aff_res; [apply mZ_pos| |exact Hres]. apply Forall_inv in Hres0. exact Hres0. }
  assert (Hr'lo : Z.of_N (RloN P) <= r') by (clear - Er F HL1 Hcr Hlo Hna Hnb Hr0 Hrb Hres Hx0 Hxm P gz r'; lia).
  assert (Hgz : 0 <= gz) by (unfold r' in Hr'lo; (clear - Er F HL1 Hcr Hlo Hna Hnb Hr'lo Hr0 Hrb Hres Hx0 Hxm P gz r'; lia)).
  split; [exact Er|]. split; [exact HL1|].
  assert (Hhd : hd 0 rz' = r').
  { unfold rz', Gs. cbn [gapsOf map trR].
    destruct (trR_hd (KR P) (map lin3e9_inv.gz (map (fun r1 => Z.to_N (KR P + 4 - 3 * r1)) rz0))
                (lin3e9_inv.gz (Z.to_N (KR P + 4 - 3 * rh)) + 4 * r' - KR P)) as [tl Etl].
    rewrite Etl. reflexivity. }
  split; [exact Hhd|]. split; [exact ER|].
  split.
  { unfold n0. rewrite <- EL. lia. }
  pose proof (lin3m3_child.childChk_cert _ _ _ _ _ _ _ _ _ HC) as Cert. rewrite !Nat2N.id in Cert.
  change (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat 4) with (U16 P0) in Cert.
  pose proof (e18_cycle13 P h c cr ltac:(unfold P; (clear - P Pb gz r'; lia)) HL HW Pb Wa rhoa na Wb rhob nb (N.to_nat sf) cEc (U16 P0)
                (N.to_nat inc) lb K0 Ke W0 r0 (Z.to_nat (gz + U16 P0)) g (rh :: rz0) X0 Xs HK HW0 Ha Hb Hra Cert
                ltac:((clear - Hr'lo P gz r'; lia)) ltac:(unfold g; (clear - HU0 Hr'lo P gz r'; lia)) HX0
                ltac:(unfold gz in *; (clear - HU0 Hr'lo P Pb gz r'; lia)) EXs ltac:(rewrite N2Nat.id; exact Hsf)) as X.
  cbv zeta in X. rewrite N2Nat.id in X.
  assert (Eg : Z.of_nat g = gz) by (unfold g; apply Z2Nat.id; exact Hgz). rewrite Eg in X.
  fold r' in X. unfold hideP in Hcap. rewrite <- Er in Hcap.
  specialize (X HI HL1 Er Hr'lo Hcap).
  fold n0 in X. fold Gs in X. fold rz' in X.
  destruct (crossSt P sf (N.of_nat n0) (N.of_nat g) Gs) as [[[Bs s'] n'] Ge].
  exact X.
Qed.
End Reservoir.
End lin3e18_cycle.

Module lin3e12_inv2.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_ret lin3r20_jumpc lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_unit2
 Znumtheory.
Local Open Scope N_scope.
Definition isSome2 (a b : option (N * N)) : bool := match a, b with Some _, Some _ => true | _, _ => false end.
Definition tail3 (w : list ps) : option (list ps) :=
  match rev w with
  | pD :: pD :: pB :: ur => Some (rev ur)
  | _ => None
  end.
Lemma tail3_ok w u : tail3 w = Some u -> w = wNF u.
Proof.
  unfold tail3. intro H.
  destruct (rev w) as [|x1 r1] eqn:Er; [discriminate|]. destruct x1; try discriminate.
  destruct r1 as [|x2 r2]; [discriminate|]. destruct x2; try discriminate.
  destruct r2 as [|x3 ur]; [discriminate|]. destruct x3; try discriminate.
  injection H as <-. rewrite <- (rev_involutive w), Er. cbn [rev]. unfold wNF. rewrite <- !app_assoc. reflexivity.
Qed.
Definition LandB2 (P : nat) (r : N) : bool :=
  let Y := (Y1 P r + 4)%Z in let Yn := Z.to_N Y in let w := lowW Yn P in
  (r mod 4 =? 3) && (RloN2 P <=? r) && (0 <=? Y)%Z && (Y + 1 <=? 2 * 4 ^ Z.of_nat (S P))%Z && (Yn mod 4 =? 0) &&
  match tail3 w with
  | Some u => isSome2 (okS (wIn u)) (okS (wOut u))
  | None => false
  end.
Theorem LandB2_ok P r : LandB2 P r = true -> LandP2 P r.
Proof.
  unfold LandB2. cbv zeta. set (Y := (Y1 P r + 4)%Z). set (Yn := Z.to_N Y). set (w := lowW Yn P).
  intro H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2].
  apply andb_prop in H as [H H1]. apply andb_prop in H as [H H0].
  apply N.eqb_eq in H. apply N.leb_le in H0. apply Z.leb_le in H1. apply Z.leb_le in H2. apply N.eqb_eq in H3.
  destruct (tail3 w) as [u|] eqn:Et; [|discriminate].
  pose proof (tail3_ok w u Et) as Ew.
  destruct (okS (wIn u)) as [[l1 s1]|] eqn:E1; [|discriminate].
  destruct (okS (wOut u)) as [[l2 s2]|] eqn:E2; [|discriminate].
  split; [exact H|]. split; [exact H0|]. split; [exact H1|]. split; [fold Y; lia|]. split.
  - assert (E : (Y mod 4 = 0)%Z).
    { rewrite <- (Z2N.id Y H1). fold Yn. change 4%Z with (Z.of_N 4). rewrite <- N2Z.inj_mod, H3. reflexivity. }
    unfold Y in E. rewrite <- E. replace (Y1 P r + 4)%Z with (Y1 P r + 1 * 4)%Z by lia. rewrite Z.mod_add by lia. reflexivity.
  - exists u. fold Y Yn w. split; [exact Ew|]. split.
    + exact (proj1 (okS_ok _ _ _ E1)).
    + exact (proj1 (okS_ok _ _ _ E2)).
Qed.
Definition Wok2 (P h : nat) (c : Z) : bool :=
  let Ym := Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h) in
  let om := lowW Ym h in
  Nat.leb 3 h && Nat.leb h P && (c mod 4 =? 3)%Z && (Ym mod 4 =? 0) &&
  match tail3 om with
  | Some u =>
    match okS (wIn u), okS (wOut u) with
    | Some (_, s1), Some (_, s2) => (N.of_nat (P - h) <=? s1) && (N.of_nat (P - h) <=? s2)
    | _, _ => false
    end
  | None => false
  end.
Definition RangeZ2 (P : nat) (rz : Z) : Prop :=
  (Z.of_N (RloN2 P) <= rz /\ 0 <= AP P - (rz - 3) + 4 < 2 * 4 ^ Z.of_nat (S P))%Z.
Theorem Wok2_land P h c r : Wok2 P h c = true -> (Z.of_N r mod mZ h = c)%Z -> RangeZ2 P (Z.of_N r) -> LandP2 P r.
Proof.
  unfold Wok2. cbv zeta. set (Ym := Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h)). set (om := lowW Ym h).
  intros H Hres (Hlo & Hr1 & Hr2).
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1].
  apply andb_prop in H as [H H0].
  apply Nat.leb_le in H. apply Nat.leb_le in H0. apply Z.eqb_eq in H1. apply N.eqb_eq in H2.
  pose proof (mZ_pos h) as Hm.
  destruct (tail3 om) as [u|] eqn:Et; [|discriminate].
  pose proof (tail3_ok om u Et) as Eom.
  destruct (okS (wIn u)) as [[l1 s1]|] eqn:Ek1; [|discriminate].
  destruct (okS (wOut u)) as [[l2 s2]|] eqn:Ek2; [|discriminate].
  apply andb_prop in H3 as [Hs1 Hs2]. apply N.leb_le in Hs1, Hs2.
  assert (Hr4 : (Z.of_N r mod 4 = 3)%Z) by (rewrite <- (mod_mZ_4 h), Hres; exact H1).
  assert (Hd : (4 * (Z.of_N r / 4) = Z.of_N r - 3)%Z).
  { pose proof (Z.div_mod (Z.of_N r) 4 ltac:((clear - Hm; lia))). (clear - Hm Hr4 Ym; lia). }
  assert (HY : (Y1 P r + 4 = AP P - (Z.of_N r - 3) + 4)%Z).
  { unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z. (clear - Hd Hm Hr4 Ym; lia). }
  assert (HYm : ((Y1 P r + 4) mod mZ h = Z.of_N Ym)%Z).
  { unfold Ym. rewrite Z2N.id by (apply Z.mod_pos_bound; exact Hm).
    pose proof (window_res h (AP P) (AP P) (Z.of_N r) c 4 4 eq_refl) as W. fold (mZ h) in W.
    unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z.
    replace (AP P + 4 - (c - c mod 4))%Z with (AP P - 4 * (c / 4) + 4)%Z
      by (pose proof (Z.div_mod c 4 ltac:((clear - Hm; lia))); (clear - H3 Hm Ym; lia)).
    apply W; [|reflexivity].
    rewrite <- Hres. symmetry. apply Z.mod_mod. (clear - Hm; lia). }
  set (Yn := Z.to_N (Y1 P r + 4)).
  assert (HY0 : (0 <= Y1 P r + 4)%Z) by (clear - HY Hm Hr1 Ym; lia).
  assert (EYn : Z.of_N Yn = (Y1 P r + 4)%Z) by (unfold Yn; apply Z2N.id; exact HY0).
  assert (EmN : Z.of_N (4 ^ N.of_nat (S h)) = mZ h) by (unfold mZ; rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (HYnm : Yn mod 4 ^ N.of_nat (S h) = Ym).
  { apply N2Z.inj. rewrite N2Z.inj_mod, EmN, EYn. exact HYm. }
  split; [apply N2Z.inj; rewrite N2Z.inj_mod; exact Hr4|].
  split; [(clear - Hlo Hm; lia)|]. split; [exact HY0|]. split; [(clear - EYn H H2 HY HYnm Hm Hr2 Ym Yn; lia)|]. split.
  { assert (E : ((Y1 P r + 4) mod 4 = 0)%Z).
    { rewrite <- (mod_mZ_4 h), HYm. change 4%Z with (Z.of_N 4). rewrite <- N2Z.inj_mod, H2. reflexivity. }
    rewrite <- E. replace (Y1 P r + 4)%Z with (Y1 P r + 1 * 4)%Z by (clear - Hm; lia). rewrite Z.mod_add by (clear - Hm; lia). reflexivity. }
  fold Yn.
  assert (Elow : lowW Yn P = lowW (Yn / 4 ^ N.of_nat h) (P - h) ++ om).
  { replace P with ((P - h) + h)%nat at 1 by (clear - H H0 H2 HYnm Hm Ym Yn; lia). rewrite lowW_app. f_equal.
    unfold om. rewrite <- HYnm. apply lowW_mod. }
  set (hi := lowW (Yn / 4 ^ N.of_nat h) (P - h)) in *.
  assert (Hhi : NF hi) by apply NF_lowW.
  assert (Lhi : length hi = (P - h)%nat) by apply lowW_length.
  exists (hi ++ u). split; [|split].
  - rewrite Elow, Eom. unfold wNF. rewrite app_assoc. reflexivity.
  - unfold wIn. rewrite <- app_assoc. apply (okS_ext_okW hi _ l1 s1 Hhi Ek1). rewrite Lhi. exact Hs1.
  - unfold wOut. rewrite <- app_assoc. apply (okS_ext_okW hi _ l2 s2 Hhi Ek2). rewrite Lhi. exact Hs2.
Qed.
Fixpoint CrossZ2 (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => (0 <= rz)%Z /\ LandP2 P (Z.to_N rz) /\ 4096 <= G2 /\ CrossZ2 P (gz G2 + 4 * rz - KR P) Gs'
  end.
End lin3e12_inv2.

Module lin3e12_ret.
Import lin3b2_rle lin3c3_marker lin3d25_train lin3d27_death lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_unit2 lin3e12_inv2.
Fixpoint trRuns (Hs : list nat) (Rr : list run) : list run :=
  match Hs with
  | [] => Rr
  | H :: Hs' => (S1, 6%N) :: (S0, N.of_nat H) :: trRuns Hs' Rr
  end.
Definition endRuns (g : N) (Rt : list run) : list run :=
  [(S1, 6%N); (S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma trRuns_den Hs Rr r : den (trRuns Hs Rr) r = trainR Hs (den Rr r).
Proof.
  induction Hs as [|H Hs IH]; [reflexivity|]. cbn [trRuns den trainR]. rewrite IH, Nat2N.id. reflexivity.
Qed.
Lemma endRuns_den g Rt r : den (endRuns g Rt) r = mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt r.
Proof. reflexivity. Qed.
Lemma btoks_N Bs : map N.to_nat (btoksN Bs) = btoks Bs.
Proof. induction Bs as [|X Bs IH]; [reflexivity|]. cbn [btoksN btoks flat_map app map]. fold (btoksN Bs) (btoks Bs). rewrite IH. reflexivity. Qed.
Lemma crossSt_ge P : forall Gs s n G, Forall (fun X => (2 <= X)%N) (fst (fst (fst (crossSt P s n G Gs)))).
Proof.
  induction Gs as [|G2 Gs IH]; intros s n G; cbn [crossSt]; [constructor|]. cbv zeta.
  specialize (IH (exS P (G - bOf (S P) s)) (exN P (G - bOf (S P) s)) (G2 - 4)%N).
  destruct (crossSt P (exS P (G - bOf (S P) s)) (exN P (G - bOf (S P) s)) (G2 - 4) Gs) as [[[Bs s'] n'] Ge].
  cbn [fst] in *. apply Forall_app. split; [exact IH|]. constructor; [lia|constructor].
Qed.
End lin3e12_ret.
