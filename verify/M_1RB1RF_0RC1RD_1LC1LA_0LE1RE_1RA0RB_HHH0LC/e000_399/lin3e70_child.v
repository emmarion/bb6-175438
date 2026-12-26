From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d23_casc lin3d32_climb lin3d44_partial.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m3_child lin3e13_turn lin3e16_child lin3e19_cert lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_ddj lin3e22_fam lin3e19_land lin3e29_pass lin3e65_child lin3e67_pre lin3e68_cert lin3e68_child lin3e68_even lin3e9_unit lin3e17_word lin3e17_abs lin3e17_val lin3m2_ahalf lin3e22_aend lin3e55_aoff lin3e55_off lin3d18_frame.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem aoff_childUN q M hb w G (n : nat) g q0 Q s a1 m t2 k0c j (gs : nat) lb K0 R : (1 <= q)%nat -> (3 <= M + q)%nat ->
  let P := (M + q + 2)%nat in
  AOffOut q M hb w G n g (ls lb K0) (lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R) ->
  debB P = true ->
  let Yz := YzE q M (Z.of_nat (hdd hb)) (Ev w - Z.of_N (G - 2)) g in
  (0 <= Yz)%Z -> 7 <= g ->
  certWB P (Z.to_N Yz) q0 Q s a1 m t2 k0c j = true ->
  (debc P <= gs)%nat ->
  (Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs)%Z ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat /\
    (15 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) = UcR P (Yz - 4 * Z.of_nat (S P) - 10) 4)%Z /\
    (3 * (Z.of_nat nf + 3 * Z.of_N sf) =
       3 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0)
       + 3 * (Z.of_nat n + Z.of_N (cellsW w) + Z.of_N (absQ G (dtsN q)) + Z.of_nat (hdd hb))
       + 3 * (Z.of_N g - 4) + 2 * FF P + 30 * Z.of_nat P + 118)%Z /\
    (Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - Uout P - Kd P - 4)%Z /\
    cfgR (ls lb K0) n (reg hb w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q))
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (2 * P + 3) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> R).
Proof.
  intros Hq HMq P HA Hdeb Yz HY0 Hg HC Hcg Hroom.
  destruct HA as (u & nE & Hu & Lu & HE & EZ & EQ & R1).
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (EE & _).
  assert (LE : length (wEof hb u) = S P) by (rewrite wE_length, Lu; unfold P; lia).
  replace (M + q + 3)%nat with (S P) in R1 by (unfold P; lia).
  pose proof (cE_cellsW (S P) _ HE LE) as EcE.
  set (rho := idx (wEof hb u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (S P) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  set (c := debc P) in *.
  assert (EY : (Z.of_N (Z.to_N Yz) = psi (FE (S P) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S P) + 8) + 2)%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Yz, YzE. lia. }
  destruct (certW_dec P rho (g - 4) (Z.to_N Yz) q0 Q s a1 m t2 k0c j Hdeb HC ltac:(lia) ltac:(lia) EY)
    as (ct & sf & inc & hf & wf & Ech & HSf & EV).
  fold c in Ech.
  destruct (OSt_facts _ _ _ _ HSf) as (HsL & _).
  destruct (child_UV P rho (g - 4) ct _ sf 4 inc c (N.to_nat nE) Ech HsL) as (_ & EU & EN).
  assert (HsL' : (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat) by (rewrite LpN_eq in HsL; lia).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout P - Kd P - 4)).
  exists sf, (N.to_nat inc + N.to_nat nE)%nat, gf.
  split; [exact HsL'|]. split; [|split; [|split]].
  - rewrite EU. f_equal. rewrite Z2N.id in EY by exact HY0. lia.
  - rewrite (Vreg_cO (2 * P + 3) _ _ HsL') in EN. rewrite EcE in EN.
    change (Z.of_nat 4) with 4%Z in EN.
    set (UU := UO (2 * P + 3) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (2 * P + 3) 0) in *.
    set (FFv := FF P) in *. set (aq := absQ G (dtsN q)) in *.
    set (cwv := cellsW w) in *. set (cwe := cellsW (wEof hb u)) in *.
    clearbody UU CO FFv aq cwv cwe. clear - EN EQ Hg. lia.
  - unfold gf; lia.
  - eapply progress_trans; [exact R1|].
    rewrite WOv_D7.
    replace gs with (c + (gs - c))%nat at 1 by lia.
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run P rho (g - 4) ct (2 * P + 3) sf 4 inc c lb K0 (N.to_nat nE) (gs - c) gf R Ech); unfold gf; lia.
Qed.
Definition cntE (M q : nat) (G : N) : Z :=
  let t := tailF M q G in (tS t + Z.of_N (tG t) + 4 + qKz (tq t - 1))%Z.
Theorem off_childUN M q k0 jw1 jw G g q0 Q s a1 m t2 k0c j (gs : nat) lb K0 R :
  offAllB M q k0 jw1 jw G g = true ->
  let P := (M + q + 2)%nat in
  debB P = true -> (0 <= YzF M q G g)%Z -> 7 <= g ->
  certWB P (Z.to_N (YzF M q G g)) q0 Q s a1 m t2 k0c j = true ->
  (debc P <= gs)%nat ->
  (Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs)%Z ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat /\
    (15 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) = UcR P (YzF M q G g - 4 * Z.of_nat (S P) - 10) 4)%Z /\
    (3 * (Z.of_nat nf + 3 * Z.of_N sf) =
       3 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) + 3 * cntE M q G
       + 3 * (Z.of_N g - 4) + 2 * FF P + 30 * Z.of_nat P + 118)%Z /\
    (Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - Uout P - Kd P - 4)%Z /\
    cfgR (ls lb K0) 2 (enc (phiO M (lin3d44_partial.fresh M)))
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (q - 1))
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (2 * P + 3) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> R).
Proof.
  intros H P Hdeb HY0 Hg HC Hcg Hroom.
  destruct (offAll_tail M q k0 jw1 jw G g H) as ((w' & n' & Hw' & Lw' & H1' & ET & ES & RT) & EMq & Hq' & HO).
  assert (HM : (1 <= M)%nat /\ (2 <= q)%nat).
  { unfold offAllB in H. cbv zeta in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. split; assumption. }
  destruct HM as [HM Hq].
  set (t := tailF M q G) in *.
  pose proof (offB_ok _ _ _ _ _ _ _ HO true w' n' (ls lb K0) (lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R) Hw' Lw' H1' ET) as HA.
  assert (EP : (tM t + tq t + 2 = P)%nat) by (unfold P; lia).
  rewrite <- EP in HA.
  pose proof (aoff_childUN (tq t) (tM t) true w' (tG t) n' g q0 Q s a1 m t2 k0c j gs lb K0 R Hq' ltac:(lia) HA) as HC2.
  cbv zeta in HC2. rewrite EP in HC2.
  change (Z.of_nat (hdd true)) with 0%Z in HC2. rewrite ET in HC2.
  assert (EYz : YzE (tq t) (tM t) 0 (tT t) g = YzF M q G g).
  { unfold YzE, YzF, YF, EvEF. cbv zeta. fold t. reflexivity. }
  rewrite EYz in HC2.
  destruct (HC2 Hdeb HY0 Hg HC Hcg Hroom) as (sf & nf & gf & HsL & EU & EN & Egf & Rn).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact EU|]. split; [|split; [exact Egf|]].
  - rewrite EN. rewrite (absQ_G (tq t) _ Hq'). unfold cntE. cbv zeta. fold t. rewrite <- qKz_eq.
    set (UU := UO (2 * P + 3) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (2 * P + 3) 0) in *.
    clearbody UU CO. clear - ES. lia.
  - destruct (fresh_reg M HM) as (ER & _). rewrite ER.
    replace (lin3d32_climb.hc (q - 1)) with (map N.to_nat (dtsN q)).
    2: { rewrite <- hc_dts. f_equal. f_equal. lia. }
    eapply evstep_progress_trans; [exact (RT (ls lb K0) _)|]. exact Rn.
Qed.
