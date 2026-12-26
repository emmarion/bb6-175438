From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3e22_aend lin3m2_ahalf lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e29_stop lin3e29_pass.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition EvES (p : nat) (T0 : Z) : Z := ((65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T0 - 76) / 15)%Z.
Theorem e29_stop_pass p (T0 : Z) w G (n : nat) g l c V Yr R : (1 <= p)%nat -> okG w -> length w = S p ->
  StopOut p T0 w G n g l (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) ->
  let Y := (EvES p T0 - (Z.of_N g - 4))%Z in
  (0 <= Y)%Z -> Z.to_N Y mod 4 = 0 -> Z.to_N Y < 4 ^ N.of_nat (S (2 * p + 5)) -> okW (lowW (Z.to_N Y) (2 * p + 5)) ->
  5 <= g -> dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  let wJ := lowW (Z.to_N Y) (2 * p + 5) in
  exists s K' cnt, stk (dg wJ) = s :: K' /\
    (Z.of_nat cnt + Z.of_N (cellsW wJ) =
     Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N g + 10)%Z /\
    cfgR l n (reg true w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN (S p)))
         (Dd *> [S0]^^(N.to_nat g) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R)))
      -[tm]->+
    cfgR (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; cnt])) 2 Yr (tc tE *> R).
Proof.
  intros Hp Hw Lw (u & nE & Hu & Lu & HE & EZ & EQ & R1) Y HY0 HY4 HYlt HYok Hg Hd wJ.
  pose proof (stop_value p T0 u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p T0).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (LE : length (wEof false u) = (2 * p + 5)%nat) by (rewrite wE_length, Lu; lia).
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (2 * p + 5) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  assert (EY : (Z.of_N (Z.to_N Y) = psi (FE (2 * p + 5) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (2 * p + 5) + 8))%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Y. lia. }
  destruct (pass_numE (2 * p + 5) rho (g - 4) (Z.to_N Y) l (N.to_nat nE) c V Yr R ltac:(lia) ltac:(lia) ltac:(lia)
              EY HY4 HYlt HYok Hd) as (Hle & s & K' & Es & R2).
  fold wJ in Hle, Es, R2.
  exists s, K', (3 + (3 * N.to_nat (rho - valW wJ) + N.to_nat nE))%nat.
  split; [exact Es|]. split.
  - pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite LE in I3. fold rho in I3. rewrite EE in I3.
    pose proof (NF_lowW (Z.to_N Y) (2 * p + 5)) as HnJ. fold wJ in HnJ.
    pose proof (okW_okG _ HYok) as HGJ. fold wJ in HGJ.
    pose proof (idx3 _ (okG_fex _ HGJ)) as I3J. unfold idx in I3J. rewrite (fex_NF _ HnJ), N.sub_0_r in I3J.
    assert (LJ : length wJ = (2 * p + 5)%nat) by apply lowW_length. rewrite LJ in I3J.
    assert (EvJ : Ev wJ = Y).
    { rewrite (Ev_NF _ HnJ). pose proof (Tv_lowW (Z.to_N Y) (2 * p + 5)) as E. fold wJ in E.
      rewrite HY4, (N.mod_small _ _ HYlt) in E. lia. }
    rewrite EvJ in I3J. unfold Y in I3J. clear - I3 I3J EQ Hle Hg. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
Theorem e29_stop_ovf p (T0 : Z) w G (n : nat) g l K rr : (1 <= p)%nat -> okG w -> length w = S p ->
  StopOut p T0 w G n g (ls l K) rr ->
  let PE := (2 * p + 5)%nat in
  let life := (EvES p T0 + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  let a := (EvES p T0 + 2 * Z.of_nat PE + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G
            + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 16)%Z in
  (life + Z.of_nat (lin3m2_ahalf.cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) n (reg true w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN (S p))) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE))))
      (lin3m2_ahalf.WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (lin3m2_ahalf.cOv PE))) *> rr).
Proof.
  intros Hp Hw Lw (u & nE & Hu & Lu & HE & EZ & EQ & R1) PE life a Hroom.
  pose proof (stop_value p T0 u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p T0).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (LE : length (wEof false u) = PE) by (unfold PE; rewrite wE_length, Lu; lia).
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & Hb). rewrite LE in Hlt, Hb. fold rho in Hlt, Hb.
  pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite LE in I3. fold rho in I3. rewrite EE in I3.
  pose proof (lin3e22_aend.psiE_life PE rho Hlt) as V3. rewrite Hb, EE in V3.
  exists (N.to_nat rho), (N.to_nat nE).
  split; [unfold a; clear - I3 EQ; lia|].
  eapply progress_trans; [exact R1|]. fold PE.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EP. rewrite N2Nat.id in EP. rewrite EP. cbn [phiF fst].
  pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EU. rewrite N2Nat.id in EU.
  assert (Hr' : (N.to_nat rho < Lp PE)%nat) by (rewrite LpN_eq in Hlt; lia).
  pose proof (lin3m2_ahalf.bc_ovf_x PE (N.to_nat rho) l K (N.to_nat nE)
                (Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (lin3m2_ahalf.cOv PE))) rr Hr') as R2.
  replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + lin3m2_ahalf.cOv PE
           + Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (lin3m2_ahalf.cOv PE)))%nat
    with (N.to_nat (g - 4)) in R2 by (unfold life in *; lia).
  exact R2.
Qed.
