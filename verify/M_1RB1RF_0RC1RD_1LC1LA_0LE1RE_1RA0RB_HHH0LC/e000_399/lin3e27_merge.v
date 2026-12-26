From L3 Require lin3e0_fastphi lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_law lin3e17_bval lin3e17_valb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma psiE_Ev PE w : okG w -> length w = PE ->
  psi (FE PE tE) (idx w) = (Ev w - 4 * Z.of_nat PE - 8)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE PE tE) (idx w) (or_introl eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF in E. cbn [isOdd levF] in E. rewrite Hb in E. specialize (E ltac:(lia) Hlt).
  rewrite E. unfold offF, rrF, hdF, baseF. cbn [isOdd tlen tc length]. lia.
Qed.
Theorem mergeB_val q s n PE rhoE nE :
  mergeB q s n (6 * LpN (q - 1) - 4) (dtsN (q - 1)) = Some (PE, rhoE, nE) ->
  let hb := (LpN q <? s)%N in
  let rho := (if hb then s - LpN q - 1 else s - 1)%N in
  let E := Ev (blkN q rho) in
  let h := Z.of_nat (hdd hb) in
  PE = (2 * q + 2)%nat /\ (s <= 2 * LpN q)%N /\ (2 <= q)%nat /\
  (3 * Z.of_N rhoE + Z.of_N nE + 3 =
     - (32 * 4 ^ Z.of_nat (q - 1) + 1) * E + (3 * Z.of_N rho + Z.of_N n) + CB q (hdd hb))%Z /\
  (psi (FE PE tE) rhoE =
     - 32 * (4 ^ Z.of_nat (q - 1) * E - cK (q - 1)) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (h + 1) + 12
     - 4 * Z.of_nat PE - 8)%Z /\
  (E = psi (FO q tE) s - 1 - Kc (FO q t1) (regN hb))%Z /\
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
  destruct (absF q (Ev w) w (6 * LpN (q - 1) - 4) (dtsN (q - 1))) as [[Zf Gf0]|] eqn:EA; [|discriminate].
  destruct (splitB Zf) as [u|] eqn:ES; [|discriminate].
  destruct (okGS (wEof hb u)) as [[l0 sl]|] eqn:EK; [|discriminate].
  rewrite absQ_dts.
  destruct ((Gf0 =? 2)%N && (62 <=? n + cellsW w + qK (q - 1) - cellsW Zf)%N)%bool eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [EG Hn]. apply N.eqb_eq in EG. apply N.leb_le in Hn. subst Gf0.
  intro E. injection E as EP Er En.
  destruct (splitB_ok Zf u ES) as [EZ Hu].
  destruct (e17_merge_abs q w Zf 2 hb 0inf 0 0inf H1 Hw Lw ltac:(lia) EA) as (KZ & LZ & IZ & EvZ & _).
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
  split; [lia|]. split; [exact Hsm|]. split; [exact H1|].
  rewrite EZ in LZ, EvZ.
  split; [|split; [|split]].
  - pose proof (e17_B_affine q hb w u n (n + cellsW w + qK (q - 1) - cellsW Zf)%N H1 Hw Lw Hu LZ EvZ
                  ltac:(rewrite <- EZ; lia) HokE) as X.
    rewrite Iw in X. rewrite ErE, <- En. exact X.
  - rewrite ErE, (psiE_Ev PE _ HokE LE).
    pose proof (Ev_wE hb u Hu) as EE. rewrite EvZ in EE.
    replace (S (length u)) with (2 * q - 3)%nat in EE by lia. lia.
  - pose proof (stOf_psi_G q hb w Hw Lw ltac:(lia)) as X. rewrite Iw, Est in X.
    rewrite psi_t1 in X. lia.
  - rewrite <- Est. unfold stOf. lia.
Qed.
Definition Cw (q : nat) (hb : bool) : Z :=
  (psi (FO q tE) 0 - Z.of_nat (lin3s3_fdesc.usedEndF q t1) - Z.of_nat (cQ q) - 1 - Kc (FO q t1) (regN hb))%Z.
Definition OGc (q : nat) (K : Z) (hb : bool) : Z :=
  (- (32 * 4 ^ Z.of_nat (q - 1) + 1) * (K + Cw q hb) + K - 3 * Z.of_N (offR (FO q t1) (regN hb)) + CB q (hdd hb))%Z.
Definition PEc (q : nat) (K : Z) (hb : bool) : Z :=
  (- 32 * (4 ^ Z.of_nat (q - 1) * (K + Cw q hb) - cK (q - 1)) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat (hdd hb) + 1)
   + 12 - 4 * Z.of_nat (2 * q + 2) - 8)%Z.
Theorem mergeB_bOf q s n PE rhoE nE (K r : Z) :
  mergeB q s n (6 * LpN (q - 1) - 4) (dtsN (q - 1)) = Some (PE, rhoE, nE) ->
  Z.of_N (bOf q s) = (K - 4 * r)%Z -> (3 * Z.of_N s + Z.of_N n = K - 3 * r)%Z ->
  let hb := (LpN q <? s)%N in
  let A := (128 * 4 ^ Z.of_nat (q - 1))%Z in
  PE = (2 * q + 2)%nat /\
  (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * r + OGc q K hb)%Z /\
  (psi (FE PE tE) rhoE = A * r + PEc q K hb)%Z.
Proof.
  intros EM Hb Hsn hb A.
  destruct (mergeB_val q s n PE rhoE nE EM) as (EP & Hs & Hq & E1 & E2 & E3 & E4). cbv zeta in E1, E2, E3, E4.
  fold hb in E1, E2, E3, E4.
  pose proof (bOf_psi q s Hs) as EB. rewrite Hb in EB.
  set (rho := (if hb then (s - LpN q - 1)%N else (s - 1)%N)) in *.
  set (E := Ev (blkN q rho)) in *.
  assert (EE : E = (K - 4 * r + Cw q hb)%Z) by (unfold Cw; lia).
  split; [exact EP|]. unfold OGc, PEc, A. subst PE.
  set (p4 := (4 ^ Z.of_nat (q - 1))%Z) in *. set (p2 := (4 ^ Z.of_nat (2 * q - 3))%Z) in *.
  set (cw := Cw q hb) in *. set (cb := CB q (hdd hb)) in *. set (ck := cK (q - 1)) in *.
  set (off := Z.of_N (offR (FO q t1) (regN hb))) in *.
  rewrite EE in E1, E2. clear - E1 E2 E4 Hsn. split; nia.
Qed.
