(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval
 e22_aend_to_aend e28_to_e28_merge e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e27_geo.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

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

Module lin3e30_e2c.
Import lin3e16_chk lin3e27_law.
Local Open Scope Z_scope.
Lemma U16'_fast P : U16' P = U16c (2 * P + 3) 4.
Proof. unfold U16'. rewrite U16c_eq. reflexivity. Qed.
End lin3e30_e2c.

Module lin3e30_carry.
(* An ascent works with every left tape and every unchanged right
   continuation.  The labels on its return reconstruct the new row. *)
Import lin3r_rules lin3r_round lin3e9_inv lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_ret lin3e12_place lin3e12_ret lin3e20_asc lin3e20_zone.
Definition WalkResult l P s n G z Rt X1 z' Rt' :=
  exists Bs a Rr,
    Arr l [] P s n G (denZ P z Rt) -[tm]->+ Walk l Bs a Rr /\
    ge2 Bs /\ (2<=a)%N /\
    gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) =
      [S0]^^(N.to_nat (X1-2)) *> denZ P z' Rt'.
Definition AscR P s n G z X1 z' := forall Rt l, WalkResult l P s n G z Rt X1 z' Rt.
Definition AscV (P : nat) (X r : Z) (z : list lev) (X1 : N) (z' : list lev) : Prop :=
  forall s n G, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscR P s n G z X1 z'.
Lemma ascR_place P s n G Gs ob z Bs s1 n1 Ge g : 1 <= P -> Crosses P s n G Gs Bs s1 n1 Ge -> placeB P s1 Ge = Some g ->
  AscR P s n G ((Gs, None, ob) :: z) (fst (newGs Bs (6 + 3 * s1 + n1)%N))
       ((snd (newGs Bs (6 + 3 * s1 + n1)%N) ++ [(6 * lin3e0_fastphi.LpF P)%N], Some g, ob) :: z).
Proof.
  intros HP (HB & _ & Cross) EPl Rt l0.
  set (Rz:=runsB P ob (runsZ (Pnx P) z Rt)).
  exists ((6+3*s1+n1)%N::Bs), (N.of_nat (6*Lp P+2)), (trRuns (dtr P) (endRuns g Rz)).
  split.
  - unfold Arr. cbn [btoks flat_map ls]. rewrite denZ_cons.
    eapply evstep_progress_trans;[apply Cross|].
    exact (place_walk l0 Bs P s1 n1 Ge g Rz HP EPl).
  - split;[constructor;[lia|exact HB]|]. split;[lia|].
    rewrite gapsR_cons,gapsR_new,denZ_cons,trailR_app,trailR_one.
    rewrite lin3e0_fastphi.LpF_eq,LpN_eq.
    replace (N.to_nat (N.of_nat (6*Lp P+2)-2)) with (N.to_nat (6*N.of_nat (Lp P))) by lia.
    reflexivity.
Qed.
Theorem ascV_nil P X r : 1 <= P -> (0 <= r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z -> (0 <= r)%Z ->
  AscV P X r [] (Z.to_N X)
       [([(6 * lin3e0_fastphi.LpF P)%N], Some (Z.to_N (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))), None)].
Proof.
  intros HP Hg Hr s n G Hs EX EG.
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
  rewrite <- EX,N2Z.id.
  exact (ascR_place P s n G [] None [] [] s n G g HP (crosses_nil _ _ _ _ Hs) EPl).
Qed.
End lin3e30_carry.

Module lin3e30_lv2.
Import lin3e20_zone.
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
(* Every crossed label turns into a gap two cells shorter.  The token
   supplied by the row above becomes the final gap. *)
Lemma newGs_labels K rs Bs a X :
  map Z.of_N (rev Bs) = X :: map (fun x=>(K+6-3*x)%Z) rs ->
  fst (newGs Bs a) = Z.to_N X /\
  snd (newGs Bs a) = map (fun x=>Z.to_N (K+4-3*x)) rs ++ [(a-2)%N].
Proof.
  intros E. assert (J:map Z.of_N (rev Bs)++[Z.of_N a] =
    X::(map (fun x=>(K+6-3*x)%Z) rs++[Z.of_N a])) by (rewrite E;reflexivity).
  destruct (newGs_vals Bs a _ _ J) as [F B].
  split;[rewrite <-F,N2Z.id;reflexivity|].
  rewrite B,map_app,map_map. cbn [map]. f_equal.
  - apply map_ext. intro v. f_equal. lia.
  - f_equal. lia.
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
  unfold CB.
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
Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3e8_arith lin3e9_inv lin3e16_turn lin3e17_ret lin3e20_asc lin3e20_zone lin3e30_carry.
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
  1 <= P -> Crosses P s n G Gs Bs s1 n1 Ge -> merges P s1 n1 Ge rhoE nE -> PEof P=PE ->
  (4100 <= g)%N -> (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
  AscR P s n G ((Gs, Some g, None) :: z) (fst (newGs Bs (5 + 3 * rhoE + nE)%N))
       ((snd (newGs Bs (5 + 3 * rhoE + nE)%N), None,
         Some (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: z).
Proof.
  intros HP (HB & _ & Cross) [Hr M] Eq Hg Room Rt l0.
  set (g':=(g-4-usedFN (FE PE tE) rhoE rhoE-N.of_nat (cOv PE))%N).
  exists Bs, (5+3*rhoE+nE)%N, (sRuns (WOv PE)++(S0,g')::runsZ (Pnx P) z Rt).
  split.
  - unfold Arr. cbn [btoks flat_map ls]. rewrite denZ_cons,denA_some by exact HP.
    eapply evstep_progress_trans;[apply Cross|].
    specialize (M g (ls l0 (btoks Bs)) (denZ (Pnx P) z Rt) Hg). rewrite Eq in M,Hr.
    refine (progress_trans _ _ _ _ M (ovf_walk _ _ _ _ _ _ _ _ Hr _)).
    unfold g'. clear - Room Hg. lia.
  - split;[exact HB|]. split;[lia|].
    rewrite gapsR_new,denZ_cons. unfold runsA,runsB. rewrite Eq. reflexivity.
Qed.
End lin3e32_lv2.

Module lin3e34_tr.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e20_zone lin3e27_geo lin3e27_merge.
Local Open Scope Z_scope.
Lemma Forall_last_ne {A} (Q : A -> Prop) (d : A) : forall l, Forall Q l -> l <> [] -> Q (last l d).
Proof.
  induction l as [|x l IH]; intros H Hne; [congruence|]. destruct l as [|y l]; [exact (Forall_inv H)|].
  change (last (x :: y :: l) d) with (last (y :: l) d). apply IH; [exact (Forall_inv_tail H)|discriminate].
Qed.
Definition lst : Type := (list Z * N * option N * option N)%type.
Definition MRof (P : nat) (M : Z) : Z :=
  128 * 4 ^ Z.of_nat P * M + PEc (S P) (KR P) true - psi (FE (2 * S P + 2) tE) 0 + Z.of_nat (cOv (2 * S P + 2)).
Section LvI.
Variables (P h:nat) (c lam kap lo M:Z).
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let MR := MRof P M.
Definition B0of : Z := KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) + 4 + Z.max 4100 (MRof P M + 4).
Let B0 := B0of.
Definition lvOf (s : lst) : lev := let '(rs, Gx, oa, ob) := s in (gapsOf P rs ++ [Gx], oa, ob).
Definition GI (s : lst) : Prop :=
  let '(rs, Gx, oa, ob) := s in
  match oa, ob with
  | None, None => B0 <= Z.of_N Gx
  | None, Some _ => K + UKv + 4104 <= Z.of_N Gx
  | Some g, None => Gx = L6 /\ (4100 <= g)%N /\ MR + 4 <= Z.of_N g
  | Some g, Some _ => Gx = L6 /\ (4100 <= g)%N
  end.
Definition capS (r : Z) (rs : list Z) : Prop :=
  muL lam ^ Z.of_nat (length rs) * vL lam kap r <= lam ^ Z.of_nat (length rs) * vL lam kap M.
Definition newL (r : Z) (rs : list Z) : list Z := trR K r (map (gOut K) rs).
End LvI.
End lin3e34_tr.

Module lin3e38_up.
Import lin3t_round lin3e20_zone lin3e34_tr.
Local Open Scope Z_scope.
Definition rsOf (s : lst) : list Z := fst (fst (fst s)).
Definition zoneOf (P:nat) (lv : option lst) (z3 : list lev) : list lev := match lv with None => z3 | Some s => lvOf P s :: z3 end.
End lin3e38_up.
