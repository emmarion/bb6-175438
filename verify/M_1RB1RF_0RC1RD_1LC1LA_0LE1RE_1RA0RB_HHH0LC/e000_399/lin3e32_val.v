From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_law lin3e17_bval lin3e17_valb lin3e22_aend lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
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
  { replace (q - 1)%nat with (S (q - 2)) at 1 by lia. cbn [qK]. replace (q - 1 - 1)%nat with (q - 2)%nat by lia.
    replace (S (q - 2)) with (q - 1)%nat by lia. reflexivity. }
  pose proof (LpN_pos (q - 1)) as HLp.
  destruct (okGS_ok _ l0 sl EK) as (HokE & _ & El & Ei).
  assert (Lu : length u = (2 * q - 4)%nat).
  { rewrite EZ, length_app in LZ. cbn [length] in LZ. lia. }
  assert (LE : length (wEof hb u) = PE) by (rewrite wE_length; lia).
  assert (ErE : rhoE = idx (wEof hb u)) by lia.
  destruct (stOf_spec q hb rho H3 H2) as (_ & _ & _ & Hsm).
  assert (Est : stOf q hb rho = s).
  { revert H2. unfold stOf, offR, rho, hb. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN q) s); cbn [regN N.eqb Pos.eqb]; intro; lia. }
  rewrite Est in Hsm.
  set (dlt := (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G)%Z).
  assert (EvZ' : Ev Zf = (4 ^ Z.of_nat (q - 1) * (Ev w + dlt) - cK (q - 1))%Z).
  { rewrite EvZ. f_equal. f_equal. unfold dlt. clear - HG6. lia. }
  split; [lia|]. split; [exact Hsm|]. split; [exact H1|]. split; [exact HG6|].
  rewrite EZ in LZ, EvZ'. replace (q + (q - 1))%nat with (2 * q - 1)%nat in LZ by lia.
  split; [|split; [|split]].
  - assert (EQz : (Z.of_N (n + cellsW w + absQ G (dtsN (q - 1)) - cellsW Zf) + Z.of_N (cellsW (u ++ [pB; pDp; pB])) + dlt
                  = Z.of_N n + Z.of_N (cellsW w) + Z.of_N (qK (q - 1)))%Z).
    { rewrite <- EZ. unfold dlt. rewrite EQ in Hn |- *. rewrite EqK. clear - Hn HG6 HLp. lia. }
    pose proof (B_affine_G q hb w u n _ dlt H1 Hw Lw Hu LZ EvZ' EQz HokE) as X.
    rewrite Iw in X. rewrite ErE, <- En. exact X.
  - rewrite ErE, (psiE_Ev PE _ HokE LE).
    pose proof (Ev_wE hb u Hu) as EE. rewrite EvZ' in EE.
    replace (S (length u)) with (2 * q - 3)%nat in EE by lia. lia.
  - pose proof (stOf_psi_G q hb w Hw Lw ltac:(lia)) as X. rewrite Iw, Est in X.
    rewrite psi_t1 in X. lia.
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
