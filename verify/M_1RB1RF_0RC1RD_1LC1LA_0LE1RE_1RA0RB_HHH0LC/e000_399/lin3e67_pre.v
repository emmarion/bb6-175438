From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d23_casc lin3d32_climb lin3d44_partial lin3m2_ahalf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d38_level0 lin3m3_child lin3e13_turn lin3e16_child lin3e19_cert lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e19_land lin3e29_stop lin3e29_pass lin3e29_first lin3e29_chain lin3e29_memo lin3e29_m3 lin3e29_p4 lin3e31_cert lin3e65_child lin3e65_tp.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cE_cellsW Pe wE : okG wE -> length wE = Pe ->
  cE Pe (idx wE) = Z.of_N (cellsW wE) + 6 * Z.of_nat Pe + 8.
Proof.
  intros Hok Hl.
  pose proof (psiE_G Pe wE Hok Hl) as E1. rewrite psiE_cells in E1.
  pose proof (idx3 _ (okG_fex _ Hok)) as E2. rewrite Hl in E2. lia.
Qed.
Definition nEcE (p : nat) (G : N) : Z :=
  Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51.
Theorem stop_child_N p k0 jw1 jw K G g kr k0c j h1 r1 k2 (gs : nat) lb K0 R : (1 <= p)%nat ->
  lin3e29_chain.stopB p k0 jw1 jw K G g = true -> kOK p K = true -> debB (2 * p + 4) = true ->
  let Yz := lin3e29_p4.YgZ p K G g 2 in
  0 <= Yz -> (7 <= g)%N ->
  certF2B (2 * p + 4) (Z.to_N Yz) kr k0c j h1 r1 k2 = true ->
  (debc (2 * p + 4) <= gs)%nat ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 <= Z.of_nat gs ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (Yz - 8 * Z.of_nat p - 30) 4 /\
    3 * (Z.of_nat nf + 3 * Z.of_N sf) =
      3 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) + 3 * nEcE p G + 3 * (Z.of_N g - 4)
      + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103 /\
    Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc (2 * p + 4)) - Uout (2 * p + 4) - Kd (2 * p + 4) - 4 /\
    cfgR (ls lb K0) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> R).
Proof.
  intros Hp HS HK Hdeb Yz HY0 Hg HC Hcg Hroom.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & Hi1).
  destruct (stopB_ok p k0 jw1 jw K G g HS HK 2%nat (ls lb K0) (lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    as (u & nE & Hu & Lu & HE & EZ & EQ & Rn).
  pose proof (stop_value p _ u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p (lin3e29_chain.TsZ p K G + 2)).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (R1 : cfgR (ls lb K0) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) (N.to_nat nE)
      (enc (fst (lin3b1_jump.phiFN (lin3b1_jump.FE (2 * p + 5) lin3t_round.tE) (idx (wEof false u)))))
      (lin3t_round.tc lin3t_round.tE *> [S0]^^(N.to_nat (g - 4)) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R)).
  { rewrite ER, <- hc_dts. exact Rn. }
  assert (LE : length (wEof false u) = (2 * p + 5)%nat) by (rewrite wE_length, Lu; lia).
  pose proof (cE_cellsW (2 * p + 5) _ HE LE) as EcE.
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (2 * p + 5) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  set (c := debc (2 * p + 4)) in *.
  assert (E25 : (2 * p + 5 = S (2 * p + 4))%nat) by lia.
  assert (EY : (Z.of_N (Z.to_N Yz) = psi (FE (S (2 * p + 4)) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S (2 * p + 4)) + 8) + 2)%Z).
  { rewrite Z2N.id by exact HY0. rewrite <- E25, EP. unfold Yz, lin3e29_p4.YgZ. lia. }
  destruct (certF2_dec (2 * p + 4) rho (g - 4) (Z.to_N Yz) kr k0c j h1 r1 k2 Hdeb HC ltac:(rewrite <- E25; lia) ltac:(lia) EY)
    as (ct & sf & inc & hf & wf & Ech & HSf & EVo).
  fold c in Ech.
  destruct (OSt_facts _ _ _ _ HSf) as (HsL & _).
  destruct (child_UV (2 * p + 4) rho (g - 4) ct _ sf 4 inc c (N.to_nat nE) Ech HsL) as (_ & EU & EN).
  replace (2 * (2 * p + 4) + 3)%nat with (4 * p + 11)%nat in * by lia.
  assert (HsL' : (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat) by (rewrite LpN_eq in HsL; lia).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout (2 * p + 4) - Kd (2 * p + 4) - 4)).
  exists sf, (N.to_nat inc + N.to_nat nE)%nat, gf.
  split; [exact HsL'|]. split; [|split; [|split]].
  - rewrite EU. f_equal. rewrite Z2N.id in EY by exact HY0. lia.
  - rewrite (Vreg_cO (4 * p + 11) _ _ HsL') in EN. rewrite <- E25 in EN. rewrite EcE in EN.
    unfold nEcE. change (Z.of_nat 4) with 4 in EN.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (4 * p + 11) 0) in *.
    set (FFv := FF (2 * p + 4)) in *. set (aq := absQ (6 * LpN p - 4) (dtsN p)) in *.
    set (cwv := cellsW (wFresh (S p))) in *. set (cwe := cellsW (wEof false u)) in *.
    clearbody UU CO FFv aq cwv cwe. clear - EN EQ Hg. lia.
  - unfold gf; lia.
  - eapply progress_trans; [exact R1|].
    rewrite WOv_D7, E25.
    replace gs with (c + (gs - c))%nat at 1 by lia.
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run (2 * p + 4) rho (g - 4) ct (4 * p + 11) sf 4 inc c lb K0 (N.to_nat nE) (gs - c) gf R Ech); unfold gf; lia.
Qed.
Definition N15 p c K gA0 gB0 k : Z :=
  UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * nEcE p (GsL p c gA0 gB0 k) + 3 * (Z.of_N (Fb2L p c K gA0 gB0 k) - 4) + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103).
Theorem pre_child p c K gA0 gB0 NA NB k (KAc KBc : list nat) k0 jw1 jw (t : N) j0 j1 j2 kr k0c j h1 r1 k2 (G : nat) X :
  (1 <= p)%nat -> 0 <= gA0 -> 0 <= gB0 -> cstOK p c = true -> kOK p K = true ->
  affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true -> (1 <= k)%nat ->
  Forall (le 2%nat) KAc -> Forall (le 2%nat) KBc ->
  MemoAf p KAc KBc (Z.to_nat gA0) (Z.to_nat NA) -> MemoBf p KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NB) ->
  prefB p c K gA0 gB0 NA NB k k0 jw1 jw t = true -> Fin X ->
  lin3e29_chain.stopB p j0 j1 j2 K (GsL p c gA0 gB0 k) (Fb2L p c K gA0 gB0 k) = true -> debB (2 * p + 4) = true ->
  0 <= YgL p c K gA0 gB0 k -> (7 <= Fb2L p c K gA0 gB0 k)%N ->
  certF2B (2 * p + 4) (Z.to_N (YgL p c K gA0 gB0 k)) kr k0c j h1 r1 k2 = true ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) =
      UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4 /\
    15 * (Z.of_nat gf - UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) = 15 * Z.of_N t - tpF15 p c K gA0 gB0 k 0 /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15 p c K gA0 gB0 k /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X))
    -[tm]->+
    cfgR (ls 0inf (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA)) nf
      (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros Hp HgA HgB HC HK Haff Hk1 HKA HKB MA MB HP HX HS Hdeb HY0 HF7 HCt Hroom Hcg.
  pose proof (memo_step p c K gA0 gB0 NA NB k Hp HgA HgB HC HK Haff Hk1 KAc KBc HKA HKB MA MB k0 jw1 jw t G X HP HX) as R1.
  cbv zeta in R1. fold (GsL p c gA0 gB0 k) in R1. fold (Fb2L p c K gA0 gB0 k) in R1.
  set (Gs := GsL p c gA0 gB0 k) in *. set (Fb2 := Fb2L p c K gA0 gB0 k) in *.
  set (g1z := gSZ p K Gs (FbE p c gA0 gB0 k (Z.of_N t - 2))) in *.
  unfold StopCfg in R1.
  destruct (stop_child_N p j0 j1 j2 K Gs Fb2 kr k0c j h1 r1 k2 (Z.to_nat g1z) 0inf
              (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA) (mk6 *> [S0]^^G *> X)
              Hp HS HK Hdeb HY0 HF7 HCt ltac:(lia) ltac:(lia)) as (sf & nf & gf & HsL & EU & EN & Egf & R2).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact EU|]. split; [|split].
  - unfold prefB in HP. cbv zeta in HP. repeat (apply andb_prop in HP as [HP ?]).
    match goal with H : endB _ _ _ _ _ (Z.of_N t - 2) = true |- _ => rename H into HE1 end.
    unfold endB in HE1. repeat (apply andb_prop in HE1 as [HE1 ?]).
    repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    assert (Eg1 : Z.of_nat (Z.to_nat g1z) = g1z) by lia. rewrite Eg1 in Egf.
    unfold g1z, gSZ in Egf. unfold FbE in Egf. rewrite Z2N.id in Egf by lia. unfold eEnd in Egf.
    unfold tpF15. fold Gs. unfold YgL. fold Gs Fb2.
    unfold YgL in EU. fold Gs Fb2 in EU.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YgZ p K Gs Fb2 2 - 8 * Z.of_nat p - 30) 4) in *.
    clearbody UU RR. lia.
  - unfold N15. fold Gs Fb2. unfold YgL in EU |- *. fold Gs Fb2 in EU |- *.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YgZ p K Gs Fb2 2 - 8 * Z.of_nat p - 30) 4) in *.
    set (FFv := FF (2 * p + 4)) in *. set (ne := nEcE p Gs) in *.
    clearbody UU RR FFv ne. clear - EU EN. lia.
  - eapply evstep_progress_trans; [exact R1|]. exact R2.
Qed.
Lemma retS_two (x : nat) (Sk : list nat) v : retS (2%nat :: x :: Sk) v = retS Sk ([S0]^^(x - 2) *> mk6 *> v).
Proof. reflexivity. Qed.
