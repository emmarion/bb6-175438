(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc d44_to_e24_end_p1 e12_to_e17_bval e16_to_e16_chk e17_to_e19_step e17_to_f74_low e22_aend_to_aend e24_coord_to_coord_p1
 e26_to_e485_digits e27_to_e28_merge m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e30_carry.
Import lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_ret lin3e12_place lin3e12_ret lin3e20_asc lin3e20_zone.
Definition AscR (P : nat) (s n G : N) (z : list lev) (X1 : N) (z' : list lev) : Prop :=
  forall Rt Bs0, exists Gs Rr1 Bs s1 n1 Ge BsN a Rr,
    runsZ P z Rt = trailRuns Gs Rr1 /\ Crosses P s n G Gs Bs s1 n1 Ge /\
    End (Bs ++ Bs0) P s1 n1 Ge (den Rr1 0inf) (BsN ++ Bs0) a Rr /\
    gapsR BsN ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X1 - 2)) *> denZ P z' Rt.
Definition AscV (P : nat) (X r : Z) (z : list lev) (X1 : N) (z' : list lev) : Prop :=
  forall s n G, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscR P s n G z X1 z'.
Theorem ascV_nil P X r : 1 <= P -> (0 <= r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z -> (0 <= r)%Z ->
  AscV P X r [] (Z.to_N X)
       [([(6 * lin3e0_fastphi.LpF P)%N], Some (Z.to_N (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))), None)].
Proof.
  intros HP Hg Hr s n G Hs EX EG Rt Bs0.
  set (g := Z.to_N (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))).
  assert (EPl : placeB P s G = Some g).
  { unfold placeB.
    assert (E1 : ((s <=? 2 * LpN (S P)) && (bOf (S P) s <=? G))%N = true).
    { apply andb_true_intro. split; apply N.leb_le; [exact Hs|]. clear - EG Hr. lia. }
    rewrite E1. cbv zeta.
    assert (E2 : (Z.of_N (G - bOf (S P) s) - lin3d25_window.UoN P - lin3s6_kd.KdC P =
                  r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z).
    { revert EG Hr. generalize (bOf (S P) s), (lin3d25_window.UoN P), (lin3s6_kd.KdC P). clear. intros. lia. }
    rewrite E2. destruct (Z.leb_spec 0 (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))) as [_|Hn]; [reflexivity|].
    exfalso. revert Hg Hn. generalize (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z. clear. intros. lia. }
  exists (@nil N). exists Rt. exists (@nil N). exists s. exists n. exists G. exists ((6 + 3 * s + n)%N :: nil).
  exists (N.of_nat (6 * Lp P + 2)). exists (trRuns (dtr P) (endRuns g Rt)).
  split; [reflexivity|]. split; [apply crosses_nil; exact Hs|]. split; [apply End_place; assumption|].
  rewrite <- EX, N2Z.id.
  rewrite gapsR_one, denZ_cons, trailR_one.
  change (runsA P (Some g) (runsB P None (runsZ (Pnx P) [] Rt))) with (trRuns (dtr P) (endRuns g Rt)).
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (6 * N.of_nat (Lp P))) by lia. reflexivity.
Qed.
End lin3e30_carry.

Module lin3e32_scal.
Import lin3e9_unit lin3e9_inv lin3e11_inv lin3e8_arith lin3e18_geo lin3e18_inv lin3e26_step lin3e26_chk.
Local Open Scope Z_scope.
Lemma reOf_val cr rl : reOf cr rl = 1021 * rl + 4 * cr.
Proof.
  unfold reOf, vv. replace (1021 * (255 * rl + cr) - cr) with ((1021 * rl + 4 * cr) * 255) by ring.
  apply Z.div_mul. lia.
Qed.
Theorem re_class_range P h c cr rz : (1 <= P)%nat -> TrG P h c cr rz -> rz <> [] ->
  (cr + 255 * c) mod mZ h = 0 ->
  1021 * vv cr (last rz 0) <= 255 * (AP P + 1) + cr ->
  reOf cr (last rz 0) mod mZ h = c /\ RangeZ P (reOf cr (last rz 0)).
Proof.
  intros HP (Hres0 & Hrng0 & _ & Hnn0) Hne Hres Hcap.
  destruct (exists_last Hne) as (l0 & x & El). rewrite El, last_last in *.
  apply Forall_app in Hres0 as [_ A0], Hrng0 as [_ A1], Hnn0 as [_ A2].
  apply Forall_inv in A0, A1, A2. destruct A1 as [A1 _].
  rewrite reOf_val. pose proof (mZ_pos h) as Hm. split.
  - pose proof (Z.div_mod x (mZ h) ltac:(lia)) as D1. rewrite A0 in D1.
    pose proof (Z.div_mod (cr + 255 * c) (mZ h) ltac:(lia)) as D2. rewrite Hres, Z.add_0_r in D2.
    pose proof (Z.mod_pos_bound x (mZ h) Hm) as Hc. rewrite A0 in Hc.
    set (t := x / mZ h) in *. set (u := (cr + 255 * c) / mZ h) in *.
    replace (1021 * x + 4 * cr) with (c + (1021 * t + 4 * u) * mZ h) by (clear - D1 D2; lia).
    rewrite Z.mod_add by lia. apply Z.mod_small. exact Hc.
  - apply RangeZ_of; [exact HP| |]; unfold vv in *; lia.
Qed.
Section Mono.
Variables (h:nat) (c cr K:Z).
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Let f (r : Z) : Z := 256 * r + cr.
Lemma removelast_cons {A} (a : A) l : l <> [] -> removelast (a :: l) = a :: removelast l.
Proof. destruct l; [congruence|reflexivity]. Qed.
Lemma trR_map : forall rs r, Geo cr (r :: rs) ->
  removelast (trR K (f r) (map (gOut K) (r :: rs))) = map f (r :: rs).
Proof.
  induction rs as [|r2 rs IH]; intros r HG.
  - reflexivity.
  - destruct HG as [E HG]. change (map (gOut K) (r :: r2 :: rs)) with (gOut K r :: map (gOut K) (r2 :: rs)).
    cbn [trR].
    assert (E2 : gOut K r + 4 * f r - K = f r2) by (unfold gOut, f, vv in *; lia).
    rewrite E2, removelast_cons.
    + rewrite (IH r2 HG). reflexivity.
    + intro E0. pose proof (trR_length K (map (gOut K) (r2 :: rs)) (f r2)) as HL. rewrite E0 in HL. discriminate.
Qed.
Lemma nextRs_map rz b : Geo cr rz -> rz <> [] ->
  nextRs K cr rz b = map f rz ++ (if b then [reOf cr (last rz 0)] else []).
Proof.
  intros HG Hne. unfold nextRs. destruct rz as [|r rs]; [congruence|]. cbn [hd]. cbv zeta.
  change (256 * r + cr) with (f r). rewrite (trR_map rs r HG). destruct b; [reflexivity|rewrite app_nil_r; reflexivity].
Qed.
Lemma class_re r : r mod mZ h = c -> reOf cr r mod mZ h = c.
Proof.
  intro A0. pose proof (mZ_pos h) as Hm. rewrite reOf_val.
  pose proof (Z.div_mod r (mZ h) ltac:(lia)) as D1. rewrite A0 in D1.
  pose proof (Z.div_mod (cr + 255 * c) (mZ h) ltac:(lia)) as D2. rewrite Hres, Z.add_0_r in D2.
  pose proof (Z.mod_pos_bound r (mZ h) Hm) as Hc. rewrite A0 in Hc.
  set (t := r / mZ h) in *. set (u := (cr + 255 * c) / mZ h) in *.
  replace (1021 * r + 4 * cr) with (c + (1021 * t + 4 * u) * mZ h) by (clear - D1 D2; lia).
  rewrite Z.mod_add by lia. apply Z.mod_small. exact Hc.
Qed.
End Mono.
End lin3e32_scal.

Module lin3e27_law.
Import lin3e16_child.
Local Open Scope Z_scope.
Section Carry.
Variable P : nat.
Let P0 := (2 * P + 3)%nat.
Let F := FF P0.
Definition CD : Z := 22 * F ^ 2 - 120 * (Z.of_nat P0 + 3) * (F + 1) - 127.
Definition U16' : Z := lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + 4.
End Carry.
End lin3e27_law.

Module lin3e30_lv2.
Import lin3k_phi lin3b1_jump lin3b2_rle lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e12_place lin3e12_ret lin3e20_asc lin3e20_zone
 lin3e30_carry.
Lemma ascR_place P s n G Gs ob z Bs s1 n1 Ge g : 1 <= P -> Crosses P s n G Gs Bs s1 n1 Ge -> placeB P s1 Ge = Some g ->
  AscR P s n G ((Gs, None, ob) :: z) (fst (newGs Bs (6 + 3 * s1 + n1)%N))
       ((snd (newGs Bs (6 + 3 * s1 + n1)%N) ++ [(6 * lin3e0_fastphi.LpF P)%N], Some g, ob) :: z).
Proof.
  intros HP HX EPl Rt Bs0. set (Rz := runsZ (Pnx P) z Rt).
  exists (Gs). exists (runsB P ob Rz). exists (Bs). exists (s1). exists (n1). exists (Ge). exists ((6 + 3 * s1 + n1)%N :: Bs).
  exists (N.of_nat (6 * Lp P + 2)). exists (trRuns (dtr P) (endRuns g (runsB P ob Rz))).
  split; [reflexivity|]. split; [exact HX|]. split.
  - apply (End_place (Bs ++ Bs0) P s1 n1 Ge g (runsB P ob Rz) HP EPl).
  - rewrite gapsR_cons.
    pose proof (gapsR_new Bs (6 + 3 * s1 + n1)%N
                  ([S1]^^6 *> [S0]^^(N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) *>
                   den (trRuns (dtr P) (endRuns g (runsB P ob Rz))) 0inf)) as E.
    rewrite E, denZ_cons, trailR_app, trailR_one. change (runsA P (Some g) ?x) with (trRuns (dtr P) (endRuns g x)).
    rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (6 * N.of_nat (Lp P))) by lia. reflexivity.
Qed.
Lemma newGs_vals : forall Bs Y X L, map Z.of_N (rev Bs) ++ [Z.of_N Y] = X :: L ->
  Z.of_N (fst (newGs Bs Y)) = X /\ snd (newGs Bs Y) = map (fun b => Z.to_N (b - 2)) L.
Proof.
  induction Bs as [|B Bs IH]; intros Y X L E.
  - cbn in E. injection E as E1 E2. subst. cbn. split; reflexivity.
  - cbn [rev] in E. rewrite map_app in E. cbn [map] in E.
    destruct (@exists_last _ L) as (L' & y & EL).
    { intro; subst L. apply (f_equal (@length Z)) in E. rewrite !app_length in E. cbn in E. lia. }
    subst L. rewrite app_comm_cons in E. apply app_inj_tail in E as [E1 E2].
    cbn [newGs]. destruct (newGs Bs B) as [X1 gs] eqn:EN. specialize (IH B X L' E1). rewrite EN in IH.
    cbn [fst snd] in IH |- *. destruct IH as [I1 I2]. split; [exact I1|]. rewrite map_app, I2. cbn [map].
    f_equal. f_equal. rewrite <- E2. lia.
Qed.
End lin3e30_lv2.

Module lin3e28_carry.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e28_cert.
Local Open Scope Z_scope.
Lemma certC_intro P0 PE rhod gbc (Yz : Z) k0 j k : PE = S P0 -> (2 <= P0)%nat -> (rhod < LpN PE)%N -> (4 <= gbc)%N ->
  psi (FE PE tE) rhod - Z.of_N gbc + (4 * Z.of_nat PE + 8) = Yz -> 0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  winC PE k0 j k (Z.to_N Yz mod 4 ^ N.of_nat (S j)) = true -> certC P0 rhod gbc k0 j k = true.
Proof.
  intros EPE HP Hr Hg EY HY0 HY5 HW. unfold certC. cbv zeta. rewrite <- EPE, EY.
  apply andb_true_intro; split; [apply andb_true_intro; split; [apply andb_true_intro; split; [apply andb_true_intro; split; [apply andb_true_intro; split|]|]|]|].
  - apply Z.leb_le. exact HY0.
  - apply Nat.leb_le. exact HP.
  - apply N.leb_le. lia.
  - apply N.leb_le. exact Hg.
  - apply N.leb_le. apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id by exact HY0.
    rewrite N2Z.inj_pow, nat_N_Z. exact HY5.
  - exact HW.
Qed.
End lin3e28_carry.

Module lin3e32_val.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn
 lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_law lin3e17_bval lin3e17_valb lin3e22_aend lin3e27_merge.
Lemma B_affine_G q hb w u (n nA : N) (dlt : Z) : (2 <= q)%nat -> okG w -> length w = q -> NF u ->
  length (u ++ [pB; pDp; pB]) = (2 * q - 1)%nat ->
  Ev (u ++ [pB; pDp; pB]) = (4 ^ Z.of_nat (q - 1) * (Ev w + dlt) - cK (q - 1))%Z ->
  (Z.of_N nA + Z.of_N (cellsW (u ++ [pB; pDp; pB])) + dlt = Z.of_N n + Z.of_N (cellsW w) + Z.of_N (qK (q - 1)))%Z ->
  okG (wEof hb u) ->
  (3 * Z.of_N (idx (wEof hb u)) + Z.of_N (nA + 9) + 3 =
   - (32 * 4 ^ Z.of_nat (q - 1) + 1) * (Ev w + dlt) + (3 * Z.of_N (idx w) + Z.of_N n) + CB q (hdd hb))%Z.
Proof.
  intros Hq Hw Lw Hu LZ EZ EQ HE.
  pose proof (idx3 w (okG_fex w Hw)) as I3. rewrite Lw in I3.
  pose proof (idx3 _ (okG_fex _ HE)) as I3E. rewrite wE_length in I3E.
  pose proof (Ev_wE hb u Hu) as EE. pose proof (cells_wE hb u Hu) as EC.
  rewrite length_app in LZ. cbn [length] in LZ.
  replace (S (length u)) with (2 * q - 3)%nat in EE by lia.
  unfold CB. set (A := (4 ^ Z.of_nat (q - 1))%Z) in *. set (B := (4 ^ Z.of_nat (2 * q - 3))%Z) in *.
  rewrite EZ in EE. lia.
Qed.
Theorem mergeG_val q s n G PE rhoE nE :
  mergeB q s n G (dtsN (q - 1)) = Some (PE, rhoE, nE) ->
  let hb := (LpN q <? s)%N in
  let rho := (if hb then s - LpN q - 1 else s - 1)%N in
  let dlt := (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G)%Z in
  let E := (Ev (blkN q rho) + dlt)%Z in
  let h := Z.of_nat (hdd hb) in
  PE = (2 * q + 2)%nat /\ (s <= 2 * LpN q)%N /\ (2 <= q)%nat /\ (6 <= G)%N /\
  (3 * Z.of_N rhoE + Z.of_N nE + 3 =
     - (32 * 4 ^ Z.of_nat (q - 1) + 1) * E + (3 * Z.of_N rho + Z.of_N n) + CB q (hdd hb))%Z /\
  (psi (FE PE tE) rhoE =
     - 32 * (4 ^ Z.of_nat (q - 1) * E - cK (q - 1)) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (h + 1) + 12
     - 4 * Z.of_nat PE - 8)%Z /\
  (E - dlt = psi (FO q tE) s - 1 - Kc (FO q t1) (regN hb))%Z /\
  (Z.of_N s = Z.of_N rho + Z.of_N (offR (FO q t1) (regN hb)))%Z.
Proof.
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq.
  set (hb := (LpN q <? s)%N). set (rho := (if hb then s - LpN q - 1 else s - 1)%N).
  destruct ((2 <=? q)%nat && (1 <=? rho)%N && (rho <? LpN q)%N)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb H3]. apply andb_prop in Eb as [H1 H2].
  apply Nat.leb_le in H1. apply N.leb_le in H2. apply N.ltb_lt in H3.
  set (w := blkN q rho).
  assert (Hw : okG w) by (apply blk_okG; exact H3).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact H3).
  destruct (absF q (Ev w) w G (dtsN (q - 1))) as [[Zf Gf0]|] eqn:EA; [|discriminate].
  destruct (splitB Zf) as [u|] eqn:ES; [|discriminate].
  destruct (okGS (wEof hb u)) as [[l0 sl]|] eqn:EK; [|discriminate].
  destruct ((Gf0 =? 2)%N && (62 <=? n + cellsW w + absQ G (dtsN (q - 1)) - cellsW Zf)%N)%bool eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [EG Hn]. apply N.eqb_eq in EG. apply N.leb_le in Hn. subst Gf0.
  intro E. injection E as EP Er En.
  destruct (splitB_ok Zf u ES) as [EZ Hu].
  assert (HG6 : (6 <= G)%N).
  { replace (q - 1)%nat with (S (q - 2)) in EA by lia. cbn [dtsN absF] in EA.
    destruct (N.leb_spec 6 G) as [HG|HG]; [exact HG|]. cbn [andb] in EA. discriminate. }
  pose proof (absF_ok _ _ _ _ _ _ H1 EA) as HA.
  destruct (abs_run q w _ _ Zf 2 HA hb 0inf 0%nat 0inf Hw Lw H1 ltac:(lia)) as (KZ & LZ & IZ & EvZ & _).
  rewrite dtsN_length in LZ. rewrite (absT_G (q - 1) (Ev w) G ltac:(lia)) in EvZ.
  pose proof (absQ_G (q - 1) G ltac:(lia)) as EQ.
  pose proof (qK_ge (q - 2)) as _.
  assert (EqK : qK (q - 1) = (6 * LpN (q - 1) + qK (q - 1 - 1))%N).
  { replace (q - 1)%nat with (S (q - 2)) at 1 by (clear - H1 HG6 Hn w;lia). cbn [qK]. replace (q - 1 - 1)%nat with (q - 2)%nat by (clear - H1 HG6 Hn w;lia).
    replace (S (q - 2)) with (q - 1)%nat by (clear - H1 HG6 Hn w;lia). reflexivity. }
  pose proof (LpN_pos (q - 1)) as HLp.
  destruct (okGS_ok _ l0 sl EK) as (HokE & _ & El & Ei).
  assert (Lu : length u = (2 * q - 4)%nat).
  { rewrite EZ, length_app in LZ. cbn [length] in LZ. clear - H1 HG6 Hn LZ Lw w;lia. }
  assert (LE : length (wEof hb u) = PE) by (rewrite wE_length; lia).
  assert (ErE : rhoE = idx (wEof hb u)) by (clear - Ei Er H1 HG6 Hn Lu hb w;lia).
  destruct (stOf_spec q hb rho H3 H2) as (_ & _ & _ & Hsm).
  assert (Est : stOf q hb rho = s).
  { revert H2. unfold stOf, offR, rho, hb. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN q) s); cbn [regN N.eqb Pos.eqb]; intro; (clear - Ei Er ErE H H1 H2 HG6 Hn Lu hb w;lia). }
  rewrite Est in Hsm.
  set (dlt := (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G)%Z).
  assert (EvZ' : Ev Zf = (4 ^ Z.of_nat (q - 1) * (Ev w + dlt) - cK (q - 1))%Z).
  { rewrite EvZ. f_equal. f_equal. unfold dlt. clear - HG6. lia. }
  split; [(clear - EP Ei Er ErE H1 HG6 Hn Lu Lw hb w;lia)|]. split; [exact Hsm|]. split; [exact H1|]. split; [exact HG6|].
  rewrite EZ in LZ, EvZ'. replace (q + (q - 1))%nat with (2 * q - 1)%nat in LZ by (clear - Ei Er ErE H1 HG6 Hn Lu hb w;lia).
  split; [|split; [|split]].
  - assert (EQz : (Z.of_N (n + cellsW w + absQ G (dtsN (q - 1)) - cellsW Zf) + Z.of_N (cellsW (u ++ [pB; pDp; pB])) + dlt
                  = Z.of_N n + Z.of_N (cellsW w) + Z.of_N (qK (q - 1)))%Z).
    { rewrite <- EZ. unfold dlt. rewrite EQ in Hn |- *. rewrite EqK. clear - Hn HG6 HLp. lia. }
    pose proof (B_affine_G q hb w u n _ dlt H1 Hw Lw Hu LZ EvZ' EQz HokE) as X.
    rewrite Iw in X. rewrite ErE, <- En. exact X.
  - rewrite ErE, (psiE_Ev PE _ HokE LE).
    pose proof (Ev_wE hb u Hu) as EE. rewrite EvZ' in EE.
    replace (S (length u)) with (2 * q - 3)%nat in EE by (clear - Ei Er ErE H1 HG6 Hn Lu hb w;lia). clear - EE Ei Er ErE H1 HG6 Hn Lu dlt hb w;lia.
  - pose proof (stOf_psi_G q hb w Hw Lw ltac:(clear - Ei Er ErE H1 H2 HG6 Hn Iw Lu hb rho w;lia)) as X. rewrite Iw, Est in X.
    rewrite psi_t1 in X. clear - Ei Er ErE H1 HG6 Hn Lu X dlt hb w;lia.
  - rewrite <- Est. unfold stOf. lia.
Qed.
Theorem mergeG_bOf q s n G PE rhoE nE (K r : Z) :
  mergeB q s n G (dtsN (q - 1)) = Some (PE, rhoE, nE) ->
  (Z.of_N (bOf q s) + (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G) = K - 4 * r)%Z ->
  (3 * Z.of_N s + Z.of_N n = K - 3 * r)%Z ->
  let hb := (LpN q <? s)%N in
  let A := (128 * 4 ^ Z.of_nat (q - 1))%Z in
  PE = (2 * q + 2)%nat /\
  (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * r + OGc q K hb)%Z /\
  (psi (FE PE tE) rhoE = A * r + PEc q K hb)%Z.
Proof.
  intros EM Hb Hsn hb A.
  destruct (mergeG_val q s n G PE rhoE nE EM) as (EP & Hs & Hq & _ & E1 & E2 & E3 & E4). cbv zeta in E1, E2, E3, E4.
  fold hb in E1, E2, E3, E4.
  pose proof (bOf_psi q s Hs) as EB.
  set (rho := (if hb then (s - LpN q - 1)%N else (s - 1)%N)) in *.
  set (dlt := (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G)%Z) in *.
  set (E := (Ev (blkN q rho) + dlt)%Z) in *.
  assert (EE : E = (K - 4 * r + Cw q hb)%Z) by (unfold Cw; lia).
  split; [exact EP|]. unfold OGc, PEc, A. subst PE.
  set (p4 := (4 ^ Z.of_nat (q - 1))%Z) in *. set (p2 := (4 ^ Z.of_nat (2 * q - 3))%Z) in *.
  set (cw := Cw q hb) in *. set (cb := CB q (hdd hb)) in *. set (ck := cK (q - 1)) in *.
  set (off := Z.of_N (offR (FO q t1) (regN hb))) in *.
  rewrite EE in E1, E2. clear - E1 E2 E4 Hsn. split; nia.
Qed.
End lin3e32_val.

Module lin3e28_free.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e16_turn lin3e17_val lin3e17_valb lin3e27_merge lin3e28_merge
 lin3e32_val.
Local Open Scope N_scope.
Lemma rho_range q s : s <= 2 * LpN q -> (psi (FO q tE) (LpN q + 1) < psi (FO q tE) s)%Z ->
  (LpN q <? s) = true /\ 1 <= s - LpN q - 1 /\ s - LpN q - 1 < LpN q.
Proof.
  intros Hs Hpsi.
  assert (H : LpN q + 2 <= s).
  { destruct (N.le_gt_cases s (LpN q + 1)) as [Hle|Hgt]; [exfalso|lia].
    assert (Hmx : LpN q + 1 <= maxSN (FO q tE)).
    { change (maxSN (FO q tE)) with (2 * LpN q). pose proof (LpN_pos q). lia. }
    pose proof (psi_mono (FO q tE) (LpN q + 1) (LpN q + 1 - s) (or_introl eq_refl) Hmx ltac:(lia)) as M.
    replace (LpN q + 1 - (LpN q + 1 - s)) with s in M by lia. lia. }
  split; [apply N.ltb_lt; lia|]. split; lia.
Qed.
Lemma band6 a b : (0 <= a <= b)%Z -> (0 <= a <= 6 * b)%Z.
Proof. lia. Qed.
Theorem mergeG_trail ent p k0 jw s n G (K r c : Z) :
  let q := S p in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q true) + Z.of_N (6 * LpN p - 6))%Z in
  s <= 2 * LpN q -> 6 <= G -> (Z.of_N (bOf q s) + (6 * Z.of_N (LpN p) - 4 - Z.of_N G) = K - 4 * r)%Z ->
  (3 * Z.of_N s + Z.of_N n = K - 3 * r)%Z ->
  (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s))%Z ->
  (0 <= D0 + 4 * r <= 6 * 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE) /\ PE = (2 * q + 2)%nat /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat p + 1) * r + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = 128 * 4 ^ Z.of_nat p * r + PEc q K true)%Z.
Proof.
  intros q D0 Hs HG6 Hb Hsn Hhb Hband Hres HW.
  pose proof (bOf_psi q s Hs) as EB.
  destruct (rho_range q s Hs ltac:(clear - EB Hhb; lia)) as (Ehb & Hr1 & Hr2).
  destruct (mergeG_res ent p k0 jw s n G K r c) as (PE & rhoE & nE & EM).
  - fold q. rewrite Ehb. exact Hr1.
  - fold q. rewrite Ehb. exact Hr2.
  - exact HG6.
  - exact Hb.
  - fold q. rewrite Ehb. exact Hband.
  - exact Hres.
  - fold q. rewrite Ehb. exact HW.
  - exists PE, rhoE, nE. split; [exact EM|].
    assert (EM' : mergeB q s n G (dtsN (q - 1)) = Some (PE, rhoE, nE)).
    { replace (q - 1)%nat with p by (unfold q; (clear - D0 Hr1 q; lia)). exact EM. }
    assert (Hb' : (Z.of_N (bOf q s) + (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G) = K - 4 * r)%Z).
    { replace (q - 1)%nat with p by (unfold q; (clear - D0 Hr1 q; lia)). exact Hb. }
    destruct (mergeG_bOf q s n G PE rhoE nE K r EM' Hb' Hsn) as (EP & OG & PEe). cbv zeta in OG, PEe.
    fold q in Ehb. rewrite Ehb in OG, PEe. replace (q - 1)%nat with p in OG, PEe by (unfold q; (clear - D0 Hr1 q; lia)).
    split; [exact EP|]. split; [exact OG | exact PEe].
Qed.
Theorem mergeB_trail ent p k0 jw s n (K r c : Z) :
  let q := S p in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q true) + Z.of_N (6 * LpN p - 6))%Z in
  s <= 2 * LpN q -> Z.of_N (bOf q s) = (K - 4 * r)%Z -> (3 * Z.of_N s + Z.of_N n = K - 3 * r)%Z ->
  (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 6 * 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE) /\ PE = (2 * q + 2)%nat /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat p + 1) * r + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = 128 * 4 ^ Z.of_nat p * r + PEc q K true)%Z.
Proof.
  intros q D0 Hs Hb Hsn Hhb Hband Hres HW.
  assert (P : (1 <= p)%nat).
  { clear - HW. unfold mwin in HW. cbv zeta in HW.
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
    repeat match goal with H : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in H end. lia. }
  pose proof (LpN_S (p - 1)) as L. pose proof (LpN_pos (p - 1)) as L1. replace (S (p - 1)) with p in L by (clear - P; lia).
  apply (mergeG_trail ent p k0 jw s n (6 * LpN p - 4) K r c Hs); [clear - L L1; lia| |exact Hsn| |exact Hband|exact Hres|exact HW];
    fold q; rewrite Hb; [clear - L L1; lia|exact Hhb].
Qed.
End lin3e28_free.

Module lin3e32_lv2.
Import lin3t_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3m3_child lin3r13_psi lin3r19_jump lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e9_ret
 lin3e12_inv2 lin3e16_child lin3e16_turn lin3e17_val lin3e17_valb lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law
 lin3e28_merge lin3e28_cert lin3e28_carry lin3e30_carry lin3e30_lv2 lin3e28_free.
Lemma trR_snoc K gs : forall r g, trR K r (gs ++ [g]) = trR K r gs ++ [(g + 4 * rAt K r gs - K)%Z].
Proof. induction gs as [|a gs IH]; intros r g; cbn [app trR rAt]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rAt_snoc K gs : forall r g, rAt K r (gs ++ [g]) = (g + 4 * rAt K r gs - K)%Z.
Proof. induction gs as [|a gs IH]; intros r g; cbn [app rAt]; [reflexivity|]. apply IH. Qed.
Lemma trR_split K gs r : trR K r gs = removelast (trR K r gs) ++ [rAt K r gs].
Proof.
  rewrite <- (trR_last K gs r). apply app_removelast_last.
  intro E. pose proof (trR_length K gs r) as HL. rewrite E in HL. discriminate.
Qed.
Lemma ascR_merge P s n G Gs g z Bs s1 n1 Ge PE rhoE nE :
  Crosses P s n G Gs Bs s1 n1 Ge -> mergeB (S P) s1 n1 Ge (dtsN P) = Some (PE, rhoE, nE) -> (4100 <= g)%N ->
  (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
  AscR P s n G ((Gs, Some g, None) :: z) (fst (newGs Bs (5 + 3 * rhoE + nE)%N))
       ((snd (newGs Bs (5 + 3 * rhoE + nE)%N), None,
         Some (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: z).
Proof.
  intros HX EM Hg Hroom Rt Bs0. set (Rz := runsZ (Pnx P) z Rt).
  destruct (mergeB_PE _ _ _ _ _ _ _ EM) as [EPE HP].
  exists Gs. exists (runsA P (Some g) Rz). exists Bs. exists s1. exists n1. exists Ge. exists Bs. exists (5 + 3 * rhoE + nE)%N.
  exists (sRuns (WOv PE) ++ (S0, (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: Rz).
  split; [reflexivity|]. split; [exact HX|]. split.
  - rewrite (denA_some P g _ HP). exact (End_merge (Bs ++ Bs0) P s1 n1 Ge (dtsN P) PE rhoE nE g Rz EM Hg Hroom).
  - rewrite gapsR_new, denZ_cons. change (runsA P None ?x) with x. unfold runsB.
    rewrite sRuns_den, lin3d40_bridge.den_cons1, sRuns_den, lin3d40_bridge.den_cons1. subst PE. reflexivity.
Qed.
Lemma ascR_carry P s n G Gs g gf z Bs s1 n1 Ge rhoE nE ct s2 inc c Y1 z'' :
  (1 <= P)%nat -> Crosses P s n G Gs Bs s1 n1 Ge ->
  mergeB (S P) s1 n1 Ge (dtsN P) = Some (S (2 * P + 3), rhoE, nE) -> (4100 <= g)%N ->
  childChk (2 * P + 3) rhoE (g - 4) ct = Some (S (Pnx P), s2, 4%nat, inc, c) ->
  let y := (Z.of_N gf - Z.of_nat c - U16' P)%Z in
  (0 <= y)%Z -> (0 <= U16' P)%Z ->
  AscR (Pnx P) s2 (inc + nE)%N (Z.to_N y) z Y1 z'' ->
  AscR P s n G ((Gs, Some g, Some gf) :: z) (fst (newGs Bs Y1)) ((snd (newGs Bs Y1), None, None) :: z'').
Proof.
  intros HP HX EM Hg HC y Hy HU HAR Rt Bs0.
  destruct (HAR Rt (Bs ++ Bs0)) as (Gs2 & Rr3 & Bs2 & s3 & n3 & Ge3 & BsN2 & a & Rr & EZ & HX2 & HE2 & EG2).
  set (Rz := runsZ (Pnx P) z Rt) in *.
  exists Gs. exists (runsA P (Some g) (runsB P (Some gf) Rz)). exists Bs. exists s1. exists n1. exists Ge. exists (BsN2 ++ Bs).
  exists a. exists Rr.
  split; [reflexivity|]. split; [exact HX|]. split.
  - rewrite (denA_some P g _ HP). unfold runsB. rewrite sRuns_den, lin3d40_bridge.den_cons1.
    rewrite EZ, trailRuns_den.
    assert (EPP : PEof P = S (2 * P + 3)) by (unfold PEof; clear; lia). rewrite EPP.
    assert (Hyc : (Z.of_nat c + U16' P <= Z.of_N gf)%Z) by (unfold y in Hy; clear - Hy; lia).
    replace (N.to_nat gf) with (c + (N.to_nat gf - c))%nat by (clear - Hyc HU; lia).
    rewrite <- app_assoc.
    eapply (End_carry (Bs ++ Bs0) P s1 n1 Ge (dtsN P) (S (2 * P + 3)) rhoE nE g (2 * P + 3) ct (Pnx P) s2 4 inc c
              (N.to_nat gf - c) (Z.to_N y) Gs2 Bs2 s3 n3 Ge3 (den Rr3 0inf) (BsN2 ++ Bs ++ Bs0) a Rr EM Hg eq_refl HC).
    + change (Z.of_nat 4) with 4%Z. unfold U16' in Hyc, HU. clear - Hyc HU. lia.
    + change (Z.of_nat 4) with 4%Z. unfold y, U16' in *. clear - Hy Hyc HU. lia.
    + exact HX2.
    + exact HE2.
  - rewrite gapsR_app, EG2, gapsR_new, denZ_cons. reflexivity.
Qed.
End lin3e32_lv2.

Module lin3e108_end.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3d44_partial lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_place
 lin3e12_ret lin3e24_end lin3e24_law lin3e24_coord lin3d18_frame lin3r20_round lin3r20_jumpc lin3e35_kap lin3e35_cst Znumtheory.
Local Open Scope Z_scope.
Definition UKg (n : nat) : Z := Uout n + Kd n.
Lemma UKg_C n : UKg n = lin3d25_window.UoN n + lin3s6_kd.KdC n.
Proof. unfold UKg. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. reflexivity. Qed.
Theorem UKg_gen n : (1 <= n)%nat -> UKg n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n - 2 - Z.of_N (lin3e9_inv.kap n).
Proof. intro Hn. pose proof (kap_kapG n) as E. rewrite UKg_C, (UoN_gen n Hn), (KdC_gen n Hn). lia. Qed.
Theorem KR_UKg n : (1 <= n)%nat -> KR n = 3 * UKg n + 8.
Proof. intro Hn. rewrite (KR_KU n Hn), (KU_closed n Hn), (UKg_gen n Hn). lia. Qed.
Theorem AP_UKg n : (1 <= n)%nat -> UKg n - AP n = 2 * Z.of_N (LpN n) + 6.
Proof. intro Hn. rewrite (AP_closed n Hn), (UKg_gen n Hn). lia. Qed.
Lemma UKg_S n : (1 <= n)%nat -> UKg n <= UKg (S n).
Proof.
  intro Hn. rewrite (UKg_gen n Hn), (UKg_gen (S n) ltac:(lia)), LpN_S. pose proof (kap_kapG (S n)) as E.
  pose proof (kapG_le 3 (S n)) as H1. pose proof (LpN_lin n) as H2. lia.
Qed.
Lemma UKg_le K : (1 <= K)%nat -> forall i, UKg K <= UKg (K + i).
Proof.
  intro HK. induction i as [|i IH]; [rewrite Nat.add_0_r; lia|].
  replace (K + S i)%nat with (S (K + i)) by lia. pose proof (UKg_S (K + i) ltac:(lia)). lia.
Qed.
Lemma LpN_diff K : forall j, exists q, Z.of_N (LpN (K + j)) - Z.of_N (LpN K) = q * 4 ^ Z.of_nat (S K).
Proof.
  induction j as [|j [q IH]]; [exists 0; rewrite Nat.add_0_r; lia|].
  replace (K + S j)%nat with (S (K + j)) by lia. rewrite LpN_S.
  pose proof (pow4_Lp (K + j)) as E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow, nat_N_Z in E. change (Z.of_N 4) with 4 in E.
  replace (Z.of_nat (S (K + j))) with (Z.of_nat (S K) + Z.of_nat j) in E by lia. rewrite Z.pow_add_r in E by lia.
  exists (q + 4 ^ Z.of_nat j). lia.
Qed.
Lemma Wok_down P K h c c' : Wok P h c = true -> (h <= K)%nat -> (K <= P)%nat -> c' mod 4 = 1 ->
  (AP K - (c' - 1)) mod mZ h = (AP P - (c - 1)) mod mZ h -> Wok K h c' = true.
Proof.
  unfold Wok. cbv zeta. intros H HhK HKP Hc' E.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1]. apply andb_prop in H as [H H0].
  apply Z.eqb_eq in H1. rewrite Hc'. rewrite H1 in H2, H3. rewrite E.
  rewrite H, H2. rewrite (proj2 (Nat.leb_le h K) HhK). cbn [andb]. change (1 =? 1) with true. cbn [andb].
  set (om := lowW (Z.to_N ((AP P - (c - 1)) mod mZ h)) h) in *.
  destruct (lastP om); try discriminate;
    (destruct (okS om) as [[l1 s1]|]; [|discriminate]);
    (destruct (okS (removelast om ++ _)) as [[l2 s2]|]; [|discriminate]);
    apply andb_prop in H3; destruct H3 as [A B]; apply N.leb_le in A, B;
    apply andb_true_intro; split; apply N.leb_le; (clear - A B E HKP;lia).
Qed.
Theorem land_down P K h c (rho : Z) : (1 <= K)%nat -> Wok P h c = true -> (h <= K)%nat -> (K <= P)%nat ->
  rho mod mZ h = c -> RangeZ K (rho - UKg P + UKg K) -> LandP K (Z.to_N (rho - UKg P + UKg K)).
Proof.
  intros HK HW HhK HKP Hres HR.
  set (rK := rho - UKg P + UKg K) in *.
  assert (HrK : 0 <= rK) by (destruct HR as [Hlo _]; lia).
  assert (Hc4 : c mod 4 = 1).
  { unfold Wok in HW. cbv zeta in HW. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [HW _].
    apply andb_prop in HW as [_ HW]. apply Z.eqb_eq in HW. exact HW. }
  pose proof (mZ_pos h) as Hm.
  destruct (Uout_mod4 P) as [u1 E1]. destruct (Kd_mod4 P) as [k1 F1]. destruct (Uout_mod4 K) as [u2 E2]. destruct (Kd_mod4 K) as [k2 F2].
  assert (Hr4 : rK mod 4 = 1).
  { unfold rK, UKg. rewrite E1, F1, E2, F2. replace (rho - (4 * u1 + 4 * k1) + (4 * u2 + 4 * k2)) with (rho + (u2 + k2 - u1 - k1) * 4) by lia.
    rewrite Z.mod_add by lia. rewrite <- (mod_mZ_4 h), Hres. exact Hc4. }
  apply (Wok_land K h (rK mod mZ h) (Z.to_N rK)).
  - apply (Wok_down P K h c (rK mod mZ h) HW HhK HKP).
    + rewrite mod_mZ_4. exact Hr4.
    + assert (HPK : (1 <= P)%nat) by lia.
      pose proof (AP_UKg K HK) as A1. pose proof (AP_UKg P HPK) as A2.
      destruct (LpN_diff K (P - K)) as [q Eq]. replace (K + (P - K))%nat with P in Eq by lia.
      assert (Ed : exists q', 4 ^ Z.of_nat (S K) = q' * mZ h).
      { exists (4 ^ Z.of_nat (K - h)). unfold mZ. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      destruct Ed as [q' Eq'].
      assert (X : forall a b, (a - (b mod mZ h - 1)) mod mZ h = (a - (b - 1)) mod mZ h).
      { intros a b. rewrite (Z.mod_eq b (mZ h)) by lia.
        replace (a - (b - mZ h * (b / mZ h) - 1)) with (a - (b - 1) + (b / mZ h) * mZ h) by lia. apply Z.mod_add. lia. }
      rewrite X, <- Hres, X.
      assert (EL : Z.of_N (LpN P) - Z.of_N (LpN K) = q * q' * mZ h) by (rewrite Eq, Eq'; ring).
      replace (AP K - (rK - 1)) with (AP P - (rho - 1) + (2 * q * q') * mZ h) by (unfold rK; lia).
      apply Z.mod_add. lia.
  - rewrite Z2N.id by exact HrK. reflexivity.
  - rewrite Z2N.id by exact HrK. exact HR.
Qed.
Lemma UO_fresh Q : UO Q t1 (N.to_nat (freshN Q)) = Uout Q.
Proof. unfold freshN, Uout, fresh. rewrite Nat2N.id. reflexivity. Qed.
Lemma fresh_gap Q (G : N) (d : Z) : (1 <= Q)%nat -> Z.of_N G = UKg (S Q) - d -> d <= UKg Q ->
  (bOf (S Q) (freshN (S Q)) <= G)%N /\ Z.of_N (G - bOf (S Q) (freshN (S Q))) = UKg Q - d.
Proof.
  intros HQ HG Hd. pose proof (bOf_UO Q (freshN (S Q)) HQ (fresh_le (S Q))) as E. rewrite UO_fresh in E.
  pose proof (Kd_S Q HQ) as EK. unfold UKg in *. lia.
Qed.
Lemma lean_chain K H g t Rt (d : Z) : (1 <= K)%nat ->
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK HL Hd HH Hg Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d HK HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL.
    pose proof (fun l0 rr => e9_unit K HK s 2 G H l0 rr (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exS K r) in *. set (n' := exN K r) in *.
    pose proof (KR_UKg K HK) as EKR. pose proof (KR_KU K HK) as EKU.
    assert (EPl : placeB K s' (H - 4) = Some g).
    { unfold placeB. replace ((s' <=? 2 * LpN (S K)) && (bOf (S K) s' <=? H - 4))%N with true.
      - cbv zeta.
        replace (Z.of_N (H - 4 - bOf (S K) s') - lin3d25_window.UoN K - lin3s6_kd.KdC K) with (Z.of_N g).
        + replace (0 <=? Z.of_N g) with true by (symmetry; apply Z.leb_le; lia). rewrite N2Z.id. reflexivity.
        + pose proof (UKg_C K). lia.
      - symmetry. apply andb_true_intro. split; apply N.leb_le; [exact Hs'|lia]. }
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - 4)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      exact (E_place _ K s' n' (H - 4)%N g Rt HK EPl).
  - pose proof (UKg_le K HK (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in *  by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite frB_S, <- app_assoc. cbn [app]. rewrite <- fresh_block.
    replace (K + S (S j))%nat with (S (S (K + j))) by lia.
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem lean_end K j Bs s n G H g t Rt : (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK Hs Hb d HL Hd HH Hg Ht.
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs|exact Hb|].
  replace (K + S j - 1)%nat with (K + j)%nat by lia.
  replace (K + S j)%nat with (S (K + j)) by lia.
  apply (lean_chain K H g t Rt d HK HL Hd HH Hg Ht j).
  unfold d. replace (K + S j)%nat with (S (K + j)) by lia. lia.
Qed.
End lin3e108_end.

Module lin3e33_trunc.
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child
 lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e20_asc lin3e20_zone lin3e26_step lin3e26_chk lin3e24_end lin3e32_scal.
Lemma split_nth {A} (d : A) : forall (l : list A) m, m < length l -> l = firstn m l ++ nth m l d :: skipn (S m) l.
Proof.
  induction l as [|x l IH]; intros m Hm; [cbn in Hm; lia|].
  destruct m as [|m]; [reflexivity|]. cbn [firstn nth skipn app]. f_equal. apply IH. cbn in Hm. lia.
Qed.
Lemma last_cons_ne {A} (x : A) l d : l <> [] -> last (x :: l) d = last l d.
Proof. destruct l; [congruence|reflexivity]. Qed.
Lemma firstn_ne {A} (l : list A) m : 1 <= m -> l <> [] -> firstn m l <> [].
Proof. destruct m; [lia|]. destruct l; [congruence|discriminate]. Qed.
Lemma hd_firstn {A} (d : A) (l : list A) m : 1 <= m -> hd d (firstn m l) = hd d l.
Proof. destruct m; [lia|]. destruct l; reflexivity. Qed.
Lemma geo_step cr : forall rz m, Geo cr rz -> 1 <= m < length rz ->
  (256 * vv cr (nth m rz 0) = 1021 * vv cr (last (firstn m rz) 0))%Z.
Proof.
  induction rz as [|r rz IH]; intros m HG Hm; [cbn in Hm; lia|].
  destruct m as [|m]; [lia|]. destruct rz as [|r2 rz]; [cbn in Hm; lia|].
  destruct HG as [E HG]. destruct m as [|m]; [exact E|].
  change (nth (S (S m)) (r :: r2 :: rz) 0%Z) with (nth (S m) (r2 :: rz) 0%Z).
  change (firstn (S (S m)) (r :: r2 :: rz)) with (r :: firstn (S m) (r2 :: rz)).
  rewrite last_cons_ne by discriminate. apply IH; [exact HG|]. cbn [length] in *. lia.
Qed.
Lemma re_at cr rz m : Geo cr rz -> 1 <= m < length rz ->
  reOf cr (last (firstn m rz) 0%Z) = (256 * nth m rz 0 + cr)%Z.
Proof.
  intros HG Hm. pose proof (geo_step cr rz m HG Hm) as E. rewrite reOf_val. unfold vv in E. lia.
Qed.
Fixpoint runsT (P : nat) (objs : list (N * list N)) (R : list run) : list run :=
  match objs with
  | [] => R
  | (y, Gs) :: t => runsA P (Some y) (trailRuns Gs (runsT P t R))
  end.
Section Trunc.
Variables (P0 h : nat) (c c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : (30 * cr = 22185 * (30 * FF P0 - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc (debc P0) 0)%Z.
Hypothesis Hres : ((cr + 255 * c) mod mZ h = 0)%Z.
Hypothesis HU0 : (0 <= U16 P0)%Z.
Hypothesis HP0 : 2 <= P0.
Hypothesis Hdeb : debB P0 = true.
Hypothesis Hcr0 : (0 <= cr)%Z.
Let HP : 1 <= P. Proof. unfold P. lia. Qed.
Let UK := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z.
Definition InvT (xm x0 : Z) (rz : list Z) (Gx : N) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  exists X0, St26 P0 l X0 (map (fB P0) rz) Gx None None [] R cf /\ (2 <= X0)%N /\ rz <> [] /\ TrG P h c cr rz /\
    (30 * hd 0%Z rz = R30 P0 c1 kp kc (debc P0) xm)%Z /\ (30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0)%Z.
Lemma StT_prefix l X0 Xs1 X Xs2 Gx R cf : (2 <= X)%N -> ge2 Xs2 ->
  St26 P0 l X0 (Xs1 ++ X :: Xs2) Gx None None [] R cf ->
  St26 P0 l X0 Xs1 (X - 2) None None [] (trailRuns (map (fun Y => (Y - 2)%N) Xs2 ++ [Gx]) R) cf.
Proof.
  intros HX HXs (Bs2 & a & Rr & HB & Ha & E & EG).
  exists (Bs2 ++ rev (X :: Xs2)), a, Rr.
  split; [apply Forall_app; split; [exact HB|apply Forall_rev; constructor; assumption]|].
  split; [exact Ha|]. split.
  - rewrite E. f_equal. rewrite <- app_assoc. f_equal.
    cbn [rev]. rewrite rev_app_distr. cbn [rev]. rewrite <- !app_assoc. reflexivity.
  - rewrite gapsR_app, EG.
    change (den (runsA (2 * P0 + 2) None (runsB (2 * P0 + 2) None (runsZ (Pnx (2 * P0 + 2)) [] R))) 0inf) with (den R 0inf).
    change (den (runsA (2 * P0 + 2) None (runsB (2 * P0 + 2) None (runsZ (Pnx (2 * P0 + 2)) []
              (trailRuns (map (fun Y => (Y - 2)%N) Xs2 ++ [Gx]) R)))) 0inf)
      with (den (trailRuns (map (fun Y => (Y - 2)%N) Xs2 ++ [Gx]) R) 0inf).
    rewrite gapsR_trail, trailRuns_den, trailR_app, trailR_one. reflexivity.
Qed.
Lemma fB_big r : RangeZ P r -> (4098 <= fB P0 r)%N /\ (fB P0 r - 2)%N = Z.to_N (KR P + 4 - 3 * r).
Proof.
  intro Hr. pose proof (gap_big P r HP HL Hr) as Hb. unfold fB. fold P. split; lia.
Qed.
Theorem e33_trunc k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m : nat) Bs2 a Rr Gx' R' :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvT xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  1 <= m < length rz ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let re := reOf cr (last rzp 0%Z) in
  let s1 := exS P (Z.to_N re) in
  let n1 := exN P (Z.to_N re) in
  let R1 := trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R in
  (forall Bs, End24 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) (den R1 0inf) (Bs2 ++ (6 + 3 * s1 + n1)%N :: Bs) a Rr) ->
  gapsR Bs2 ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat Gx') *> den R' 0inf ->
  exists cf', cf -[tm]->+ cf' /\ InvT x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [re]) Gx' R' lb cf' /\
    re = (256 * rm + cr)%Z /\ (Z.of_N (6 + 3 * s1 + n1) = KR P + 6 - 3 * re)%Z /\
    (Z.of_N (bOf (S P) s1) = KR P - 4 * re)%Z /\ (s1 <= 2 * LpN (S P))%N.
Proof.
  intros (Ca & Cb & Erb & Era & Ex0 & Hq0 & Hq5 & HWn & _) (X0 & HS & HX0 & Hne & HT & E30 & EL30) Hm rzp rm Hcap
    re s1 n1 R1 HEnd EG'.
  pose proof (split_nth 0%Z rz m ltac:(lia)) as Erz. fold rzp rm in Erz.
  pose proof HT as (_ & Hrng & Hgeo & _).
  assert (Hrm : RangeZ P rm).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hsk : Forall (RangeZ P) (skipn (S m) rz)).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv_tail Hr). }
  destruct (fB_big rm Hrm) as [Hf1 Hf2].
  assert (Hge : ge2 (map (fB P0) (skipn (S m) rz))).
  { apply Forall_map. eapply Forall_impl; [|exact Hsk]. intros r Hr. cbv beta. destruct (fB_big r Hr). clear - H;lia. }
  assert (Egs : map (fun Y => (Y - 2)%N) (map (fB P0) (skipn (S m) rz)) = gapsOf P (skipn (S m) rz)) by apply gaps_blk.
  assert (HSp : St26 P0 (resL (resL lb nb Wb) na Wa) X0 (map (fB P0) rzp) (fB P0 rm - 2) None None [] R1 cf).
  { unfold R1. rewrite <- Egs. apply StT_prefix; [lia|exact Hge|].
    rewrite Erz, map_app in HS. exact HS. }
  assert (Hnep : rzp <> []) by (apply firstn_ne; [(clear - Hm;lia)|exact Hne]).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (E30p : (30 * hd 0%Z rzp = R30 P0 c1 kp kc (debc P0) xm)%Z) by (unfold rzp; rewrite hd_firstn by lia; exact E30).
  destruct (e26_front P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb rzp X0
              (map (fB P0) rzp) xm x0 (fB P0 rm - 2) None None [] R1 cf Ca Cb Erb Era Ex0 Hq0 Hq5 HWn HSp HX0
              (gaps_blk P rzp) Hnep HTp E30p EL30 ltac:(clear - HP0 Hf1 Hf2 Hres P rm;lia) Hcap)
    as (Ball & X0' & Run & HBall & ErevB & HX0' & EL30' & HT' & HTall & Hlen & E30' & Hs1 & HU & HbO & Hre0).
  fold P in Run, ErevB, HT', HTall, Hs1, HU, HbO. fold re in Run, HTall, Hs1, HU, HbO, Hre0. fold s1 n1 in Run, Hs1, HU, HbO.
  change (den (runsA P None (runsB P None (runsZ (Pnx P) [] R1))) 0inf) with (den R1 0inf) in Run.
  assert (EGm : (fB P0 rm - 2 - 4)%N = Z.to_N (KR P - 3 * rm)).
  { rewrite Hf2. pose proof (gap_big P rm HP HL Hrm). clear - H HP0 Hf1 Hres P rm;lia. }
  rewrite EGm in Run.
  destruct (end24_run lb Ball P s1 n1 _ _ _ a Rr (HEnd Ball) HBall) as (Run3 & HB' & Ha).
  assert (EBall : Ball = rev (X0' :: map (fB P0) (rzNext P0 cr rzp)))
    by (apply (f_equal (@rev N)) in ErevB; rewrite rev_involutive in ErevB; exact ErevB).
  assert (Hne' : rzNext P0 cr rzp <> []).
  { intro E. rewrite E in Hlen. destruct rzp; [congruence|discriminate]. }
  exists (Walk lb (Bs2 ++ (6 + 3 * s1 + n1)%N :: Ball) a Rr).
  split; [eapply progress_trans; [exact Run|exact Run3]|].
  split; [|split; [exact (re_at cr rz m Hgeo Hm)|split; [exact HU|split; [exact HbO|exact Hs1]]]].
  exists X0'. split.
  { exists Bs2, a, Rr. split; [apply Forall_app in HB'; exact (proj1 HB')|]. split; [exact Ha|]. split.
    - f_equal. f_equal. rewrite map_app. cbn [map rev]. rewrite rev_app_distr. cbn [rev app]. rewrite EBall. cbn [rev].
      f_equal. unfold fB. fold P. rewrite <- HU, N2Z.id. reflexivity.
    - exact EG'. }
  split; [exact HX0'|]. split; [intro E; apply app_eq_nil in E as [_ E]; discriminate|].
  split; [exact HTall|]. split; [|exact EL30'].
  destruct (rzNext P0 cr rzp) as [|r0 t]; [congruence|exact E30'].
Qed.
Theorem e33_place k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m : nat) :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvT xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  1 <= m < length rz ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  (UK <= reOf cr rm)%Z ->
  exists cf', cf -[tm]->+ cf' /\
    InvT x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [reOf cr (last rzp 0%Z)]) (6 * lin3e0_fastphi.LpF P)%N
      (runsA P (Some (Z.to_N (reOf cr rm - UK))) (trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R)) lb cf'.
Proof.
  intros HR HI Hm rzp rm Hcap Hpl.
  set (re := reOf cr (last rzp 0%Z)). set (s1 := exS P (Z.to_N re)). set (n1 := exN P (Z.to_N re)).
  set (R1 := trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R).
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (_ & Hrng & Hgeo & _).
  assert (Hrm : RangeZ P rm).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  pose proof (gap_big P rm HP HL Hrm) as Hgb.
  pose proof (re_at cr rz m Hgeo Hm) as Ere. fold rzp rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hlo _]; lia).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [lia|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range P h c cr rzp HP HTp Hnep Hres Hcap) as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : (0 <= re)%Z) by (destruct Hrg as [Hlo _]; (clear - Ere Hcl Hcr0 Hlo Hres P re rm rzp;lia)).
  assert (HLd : LandP P (Z.to_N re)).
  { apply (Wok_land P h c (Z.to_N re) HW); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child P HP (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0. fold s1 in Hs1, HbO.
  assert (Erv : reOf cr rm = (4 * re - 3 * rm)%Z) by (rewrite reOf_val, Ere; ring).
  assert (EPl : placeB P s1 (Z.to_N (KR P - 3 * rm)) = Some (Z.to_N (reOf cr rm - UK))).
  { unfold placeB. replace ((s1 <=? 2 * LpN (S P)) && (bOf (S P) s1 <=? Z.to_N (KR P - 3 * rm)))%N with true.
    - cbv zeta.
      replace (Z.of_N (Z.to_N (KR P - 3 * rm) - bOf (S P) s1) - lin3d25_window.UoN P - lin3s6_kd.KdC P)%Z
        with (reOf cr rm - UK)%Z.
      + replace (0 <=? reOf cr rm - UK)%Z with true; [reflexivity|]. symmetry. apply Z.leb_le. lia.
      + unfold UK. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia.
    - symmetry. apply andb_true_intro. split; apply N.leb_le; [exact Hs1|]. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
  destruct (e33_trunc k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx R cf m [] (N.of_nat (6 * Lp P + 2))
              (trRuns (dtr P) (endRuns (Z.to_N (reOf cr rm - UK)) R1)) (6 * lin3e0_fastphi.LpF P)%N
              (runsA P (Some (Z.to_N (reOf cr rm - UK))) R1) HR HI Hm Hcap) as (cf' & Run & HI' & _).
  - intro Bs. cbn [app]. fold rzp re s1 n1 rm R1. exact (E_place Bs P s1 n1 _ _ R1 HP EPl).
  - cbn [gapsR]. unfold runsA. rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (6 * N.of_nat (Lp P))) by (clear; lia).
    reflexivity.
  - exists cf'. split; [exact Run|exact HI'].
Qed.
Variables K UKv APv : Z.
Variable L6 : N.
Hypothesis HK : K = KR P.
Hypothesis EUK : UKv = UK.
Hypothesis EAP : APv = AP P.
Hypothesis EL6 : L6 = (6 * lin3e0_fastphi.LpF P)%N.
Definition stT : Type := (list Z * N * list (N * list N))%type.
Definition nxtT (m : nat) (st : stT) : stT :=
  let '(rz, Gx, objs) := st in
  (nextRs K cr (firstn m rz) true, L6,
   (Z.to_N (reOf cr (nth m rz 0%Z) - UKv), map (fun r => Z.to_N (K + 4 - 3 * r)) (skipn (S m) rz) ++ [Gx]) :: objs).
Definition okT (m : nat) (st : stT) : bool :=
  let '(rz, Gx, objs) := st in
  ((1 <=? m) && (m <? length rz) && (1021 * vv cr (last (firstn m rz) 0%Z) <=? 255 * (APv + 1) + cr)%Z &&
   (UKv <=? reOf cr (nth m rz 0%Z))%Z)%bool.
Definition InvS (xm x0 : Z) (st : stT) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  let '(rz, Gx, objs) := st in InvT xm x0 rz Gx (runsT P objs R) l cf.
Theorem e33_step k0 j Wa rhoa na Wb rhob nb lb xm x0 st R cf m :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvS xm x0 st R (resL (resL lb nb Wb) na Wa) cf -> okT m st = true ->
  exists cf', cf -[tm]->+ cf' /\ InvS x0 (Z.of_nat rhoa) (nxtT m st) R lb cf'.
Proof.
  destruct st as [[rz Gx] objs]. intros HR HI HO. unfold okT in HO.
  apply andb_prop in HO as [HO H4]. apply andb_prop in HO as [HO H3]. apply andb_prop in HO as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. apply Z.leb_le in H3, H4. rewrite EAP in H3. rewrite EUK in H4.
  unfold InvS in HI.
  destruct (e33_place k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx (runsT P objs R) cf m HR HI (conj H1 H2) H3 H4)
    as (cf' & Run & HI').
  exists cf'. split; [exact Run|]. unfold nxtT, InvS. cbn [runsT].
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  assert (HTp : TrG P h c cr (firstn m rz)) by (apply TrG_firstn; exact HT).
  rewrite HK. unfold P in HTp |- *. rewrite (nextRs_eq P0 h c cr (firstn m rz) true HL HTp).
  rewrite EUK, EL6. exact HI'.
Qed.
End Trunc.
End lin3e33_trunc.

Module lin3e108_l1b.
Import lin3b1_jump lin3e35_kap lin3e35_cst Znumtheory Zpow_facts lin3e108_end.
Local Open Scope Z_scope.
Lemma UKg_lo K : (1 <= K)%nat -> 8 * Z.of_N (LpN K) - 5 * Z.of_nat K - 2 <= UKg K.
Proof. intro HK. rewrite (UKg_gen K HK). pose proof (kap_kapG K) as E. pose proof (kapG_le 3 K) as H. lia. Qed.
End lin3e108_l1b.

Module lin3e772_res.
Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_val lin3e17_valb lin3e19_can lin3e22_climb lin3e27_merge lin3e28_merge lin3e28_free.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma p4_NZ p : Z.of_N (p4 p)=4^Z.of_nat p.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma window_sign ent p k0 jw d :
 let M:=4^Z.of_nat (S (S jw)) in
 mwin ent p k0 jw (Z.to_N (d mod M))=true ->
 (S (S jw)<=p)%nat /\ d mod M<>0.
Proof.
 intros M H. unfold mwin in H. cbv zeta in H.
 repeat match goal with H:(_ && _)%bool=true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H end.
 split;[lia|]. intro E. rewrite E in *. discriminate.
Qed.
Theorem signed_win ent p k0 jw s n G d :
 let q:=S p in let hb:=(LpN q <? s)%N in
 let rho:=if hb then (s-LpN q-1)%N else (s-1)%N in
 let X:=4^Z.of_nat p in let M:=4^Z.of_nat (S (S jw)) in
 (1<=rho<LpN q)%N -> (6<=G)%N ->
 Ev (blkN q rho)-Z.of_N (G-2)=8*X-d ->
 4-8*X<d -> 15*d<=112*X ->
 mwin ent p k0 jw (Z.to_N (d mod M))=true ->
 exists PE rhoE nE,mergeB q s n G (dtsN p)=Some (PE,rhoE,nE).
Proof.
 intros q hb rho X M [R L] H E U B W.
 destruct (window_sign ent p k0 jw d W) as [A N0]. fold M in N0.
 assert (P:0<M) by (unfold M;apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mod_pos_bound d M P) as Bound.
 assert (T:0<=8*X-d) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(clear - Bound M P;lia) ltac:(clear - Bound M N0 P;lia));unfold X in *;(clear - B Bound E H M N0 P U X q rho;lia)).
 assert (Scale:X=4^Z.of_nat (p-S (S jw))*M).
 { unfold X,M. rewrite <-Z.pow_add_r by lia. f_equal;(clear - A Bound H M N0 P;lia). }
 refine (slope_win ent p k0 jw s n G (Z.to_N (8*X-d)) (Z.to_N (d mod M)) R L H _ _ _ _ _ W).
 - rewrite Z2N.id by exact T. exact E.
 - apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by exact T. fold X. clear - B Bound M P X;lia.
 - apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by exact T.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by (clear - Bound M N0 P;lia). fold X. lia.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 Bound).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S jw)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold M;lia).
   rewrite !p4_NZ,!Z2N.id by (clear - Bound M N0 P T X;lia). fold M.
   replace (8*X-d) with (-d+(8*4^Z.of_nat (p-S (S jw)))*M) by (rewrite Scale;ring).
   rewrite Z.mod_add by lia. apply Z.mod_opp_l_nz;(clear - Bound M N0 P;lia).
Qed.
Definition offset p hb K r :=
 2*4^Z.of_nat (S p)-(K+Cw (S p) hb)+Z.of_N (6*LpN p-6)+4*r.
Lemma hit_offset p s G K r :
 let q:=S p in let hb:=(LpN q <? s)%N in
 let rho:=if hb then (s-LpN q-1)%N else (s-1)%N in
 (1<=rho<LpN q)%N -> (6<=G)%N ->
 Z.of_N (bOf q s)+(6*Z.of_N (LpN p)-4-Z.of_N G)=K-4*r ->
 Ev (blkN q rho)-Z.of_N (G-2)=8*4^Z.of_nat p-offset p hb K r.
Proof.
 intros q hb rho [R L] H B.
 pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 R L ltac:(clear;lia)) as E.
 fold hb rho in E. rewrite E. unfold offset. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 fold q. pose proof (LpN_pos p). lia.
Qed.
End lin3e772_res.

Module lin3xv8_fall.
(* The nested late crossing on the tape, the nesting depth a variable.
   State: a fresh climber of level L with room deficit d (its gap is UKg L - d), in front of a trail of markers with gaps Hs.
   One contact (F_step): the climber falls j levels, leaves the marker 3 d - 10 there, pays 4 d - 12 out of the next gap H, and stands again as a fresh climber with deficit 4 d - 12 - H.  d <= 0 (F_stop): it frees the dead train of L markers and stops.
   Any number of contacts; no level, no base definition. *)
Import lin3t_round lin3m1_shed lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3d44_partial lin3e9_unit lin3e9_inv
 lin3e12_place lin3e12_ret lin3e24_end lin3e24_law Znumtheory lin3d18_frame lin3e20_zone lin3e18_geo lin3e26_step lin3e108_end lin3e24_coord
 lin3e24_law_p1 lin3e24_coord_p1.
Local Open Scope Z_scope.
Inductive Fall : nat -> Z -> list N -> list N -> nat -> N -> list N -> Prop :=
| F_stop L d g Hr : (1 <= L)%nat -> d <= 0 -> Z.of_N g = - d -> Fall L d Hr [] L g Hr
| F_step L j d H Hs bs Lf g Hr : (1 <= L)%nat -> Kd L + lin3d16_comp.Tthr L <= d -> (j = 0%nat \/ d <= UKg L) -> Z.even d = true ->
    4 * d - 12 - Z.of_N H <= UKg L ->
    Fall L (4 * d - 12 - Z.of_N H) Hs bs Lf g Hr ->
    Fall (L + j) d (H :: Hs) (bs ++ Z.to_N (3 * d - 10) :: frB L j) Lf g Hr.
Lemma Kd_ev K : Z.even (Kd K) = true.
Proof. destruct (Kd_mod4 K) as (x & E). rewrite E. apply Z.even_spec. exists (2 * x). ring. Qed.
Lemma ev_sub K d : Z.even d = true -> Z.even (Kd K - d) = true.
Proof. intro H. rewrite Z.even_sub, H, Kd_ev. reflexivity. Qed.
Lemma Kd_ge8 P : 8 <= Kd (S P).
Proof.
  induction P as [|P IH]; [cbn; lia|]. rewrite (Kd_S (S P) ltac:(lia)). pose proof (Kturn_nonneg (S P) ltac:(lia)). lia.
Qed.
Lemma contact_step Bs P (e : Z) G H R Bs' a Rr :
  e <= - lin3d16_comp.Tthr (S P) -> Z.even e = true -> Z.of_N G = Uout (S P) + e ->
  let d := Kd (S P) - e in let d' := 4 * d - 12 - Z.of_N H in
  forall h, Z.of_N h = UKg (S P) - d' ->
  End24 (Z.to_N (3 * d - 10) :: Bs) P (freshN (S P)) 2 h R Bs' a Rr ->
  End24 Bs P (freshN (S P)) 2 G (trailR [H] R) Bs' a Rr.
Proof.
  intros Hc Hev HG d d' h Hh HE. set (K := S P) in *.
  assert (HK : (1 <= K)%nat) by (unfold K; lia).
  assert (Hneg : e < 0) by (unfold lin3d16_comp.Tthr, lin3d14_kappa.e in Hc; lia).
  pose proof (Kd_ge8 P) as HKd. fold K in HKd.
  pose proof (Cdef_const K HK) as C. unfold Cdef in C.
  assert (Em : Z.to_N (3 * d - 10) = N.of_nat (3 + Z.to_nat (mE K e))).
  { rewrite (mE_deficit K e HK). unfold d. unfold lin3d16_comp.Tthr, lin3d14_kappa.e in Hc. lia. }
  rewrite Em in HE.
  apply (E_comp Bs P G H (N.of_nat (3 + Z.to_nat (mE K e))) h); [|exact HE].
  apply (lin3e24_end_p1.comp_even K e G H h HK Hc Hev HG).
  unfold Hblank, cA in *. change (lin3d18_comp.gterm 0) with 0. rewrite N_nat_Z, Hh. unfold d', d, UKg. lia.
Qed.
Lemma chain_step L H R Bs' a Rr : (1 <= L)%nat -> forall j Bs d G,
  Z.of_N G = UKg (L + j) - d -> Kd L + lin3d16_comp.Tthr L <= d -> (j = 0%nat \/ d <= UKg L) -> Z.even d = true ->
  let d' := 4 * d - 12 - Z.of_N H in forall h, Z.of_N h = UKg L - d' ->
  End24 (Z.to_N (3 * d - 10) :: frB L j ++ Bs) (L - 1) (freshN L) 2 h R Bs' a Rr ->
  End24 Bs (L + j - 1) (freshN (L + j)) 2 G (trailR [H] R) Bs' a Rr.
Proof.
  intros HL. induction j as [|j IH]; intros Bs d G HG Hlo Hhi Hev d' h Hh HE.
  - rewrite Nat.add_0_r in *. destruct L as [|P]; [lia|]. replace (S P - 1)%nat with P in * by lia. cbn [frB seq map app] in HE.
    apply (contact_step Bs P (Kd (S P) - d) G H R Bs' a Rr ltac:(lia) (ev_sub _ _ Hev) ltac:(unfold UKg in HG; lia) h).
    + replace (Kd (S P) - (Kd (S P) - d)) with d by ring. exact Hh.
    + replace (Kd (S P) - (Kd (S P) - d)) with d by ring. exact HE.
  - destruct Hhi as [Z0|Hhi]; [discriminate|].
    pose proof (UKg_le L HL j) as Mo.
    set (g1 := Z.to_N (UKg (L + j) - d)). assert (G1 : Z.of_N g1 = UKg (L + j) - d) by (unfold g1; lia).
    specialize (IH (N.of_nat (6 * Lp (L + S j) + 2) :: Bs) d g1 G1 Hlo (or_intror Hhi) Hev h Hh).
    rewrite frB_S, <- app_assoc in HE. specialize (IH HE). rewrite <- fresh_block in IH.
    pose proof (Kd_S (L + j) ltac:(lia)) as KS. replace (L + S j)%nat with (S (L + j)) in * by lia.
    replace (S (L + j) - 1)%nat with (L + j)%nat by lia.
    apply (E_shed Bs (L + j) (freshN (S (L + j))) 2 (Kd (S (L + j)) - d) G g1); [lia|apply fresh_le| | |exact IH].
    + unfold freshN, fresh. rewrite Nat2N.id. unfold UKg in HG. unfold Uout in HG. unfold Uout. lia.
    + unfold UKg in G1. lia.
Qed.
Theorem fall_end L d Hs bs Lf g Hr : Fall L d Hs bs Lf g Hr -> forall Bs G Rt, Z.of_N G = UKg L - d ->
  End24 Bs (L - 1) (freshN L) 2 G (trailR Hs (den Rt 0inf)) (bs ++ Bs) (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  induction 1 as [L d g Hr HL Hd Hg|L j d H Hs bs Lf g Hr HL Hlo Hhi Hev Hn HF IH]; intros Bs G Rt HG.
  - cbn [app]. rewrite <- trailRuns_den. apply (E_free Bs L (Kd L - d) G g _ HL); unfold UKg in HG; lia.
  - change (trailR (H :: Hs) (den Rt 0inf)) with (trailR [H] (trailR Hs (den Rt 0inf))).
    set (h := Z.to_N (UKg L - (4 * d - 12 - Z.of_N H))).
    assert (Hh : Z.of_N h = UKg L - (4 * d - 12 - Z.of_N H)) by (unfold h; lia).
    apply (chain_step L H _ _ _ _ HL j Bs d G HG Hlo Hhi Hev h Hh).
    rewrite <- app_assoc. cbn [app]. exact (IH _ h Rt Hh).
Qed.
(* a landed climber (s, n) of level K whose gap leaves the deficit d: it leaves its block and falls. *)
Lemma fall_shed Bs K s n G Hs bs Lf g Hr Rt d : (1 <= K)%nat -> (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= G)%N ->
  Z.of_N (G - bOf (S K) s) = UKg K - d -> Fall K d Hs bs Lf g Hr ->
  End24 Bs K s n G (trailR Hs (den Rt 0inf)) (bs ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  intros HK Hs' Hb HG HF. pose proof (bOf_UO K s HK Hs') as EB.
  apply (E_shed Bs K s n (Z.of_N G - UO (S K) t1 (N.to_nat s)) G (G - bOf (S K) s)%N); [exact HK|exact Hs'|lia|lia|].
  exact (fall_end K d Hs bs Lf g Hr HF _ _ Rt HG).
Qed.
(* the first contact: deficit d at the closing gap H; the fall starts at the contact level K with deficit df = 4 d + 12 - H. *)
Lemma fall_chain K H Hs bs Lf g Hr Rt t (d : Z) : (2 <= K)%nat ->
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  let df := 4 * d + 12 - Z.of_N H in
  0 <= df <= UKg K -> Fall K df Hs bs Lf g Hr -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (trailR Hs (den Rt 0inf)))
        (bs ++ t :: frB K (S j) ++ Bs)
        (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  intros HK HL Hd HH df Hdf HF Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL.
    pose proof (fun l0 rr => e9_unit K ltac:(lia) s 2 G H l0 rr (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exS K r) in *. set (n' := exN K r) in *.
    pose proof (KR_UKg K ltac:(lia)) as EKR. pose proof (KR_KU K ltac:(lia)) as EKU.
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - 4)%N).
    + split; [constructor; [(clear - s;lia)|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      apply (fall_shed _ K s' n' (H - 4)%N Hs bs Lf g Hr Rt df ltac:(clear - HK;lia) Hs'); [unfold UKg, df in *; (clear - EKR ER Er Er' HH Hdf r s';lia)|unfold UKg, df in *; (clear - EKR ER Er Er' HH Hdf r s s';lia)|exact HF].
  - pose proof (UKg_le K ltac:(lia) (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in * by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite (frB_S K (S j)), <- (app_assoc (frB K (S j))). cbn [app].
    replace (K + S (S j))%nat with (S (S (K + j))) by lia. rewrite <- (fresh_block (S (S (K + j)))).
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem fall_endD K j Bs s n G H Hs bs Lf g Hr t Rt : (2 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  let df := 4 * d + 12 - Z.of_N H in
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  0 <= df <= UKg K -> Fall K df Hs bs Lf g Hr -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (trailR Hs (den Rt 0inf)))
        (bs ++ t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs)
        (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  intros HK Hs' Hb d df HL Hd HH Hdf HF Ht.
  assert (Ed0 : Z.of_N (G - bOf (S (K + S j)) s) = UKg (K + S j) - d) by (unfold d; ring).
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs'|exact Hb|]. clearbody d.
  assert (E1 : (K + S j - 1)%nat = (K + j)%nat) by (clear; lia). assert (E2 : (K + S j)%nat = S (K + j)) by (clear; lia).
  rewrite E1. rewrite E2 in *.
  exact (fall_chain K H Hs bs Lf g Hr Rt t d HK HL Hd HH Hdf HF Ht j _ _ Ed0).
Qed.
End lin3xv8_fall.
