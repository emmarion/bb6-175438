From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e17_ddj lin3e17_bval lin3m2_ahalf lin3e22_climb lin3e22_aend lin3e29_climb lin3e29_stop lin3e29_pass.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition AOffOut (q M : nat) (hb : bool) (w : list ps) (G : N) (n : nat) (g : N) (l rr : side) : Prop :=
  exists u nE,
    NF u /\ length u = (M + q - 3)%nat /\ okG (wEof hb u) /\
    Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN q) /\
    nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN q) + 7 + N.of_nat (hdd hb) /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) (Dd *> [S0]^^(N.to_nat g) *> rr))
      -[tm]->+
    cfgR l (N.to_nat nE) (enc (fst (phiFN (FE (M + q + 3) tE) (idx (wEof hb u))))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Section Off.
Variables (q M k0 jw : nat) (x m : N).
Hypothesis Hk0 : (2 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hq : (2 * k0 + jw <= q)%nat.
Hypothesis HjM : (jw <= M)%nat.
Hypothesis Hsz : 4 * N.of_nat (M + q) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW x jw).
Hypothesis Hlo : p4 M + p4 q <= x + 2 * p4 (S q) + p4 (S (S q)) * m.
Hypothesis Hhi : x + 2 * p4 (S q) + p4 (S (S q)) * m < p4 (S M).
Theorem aoff hb w G (n : nat) g l rr : okG w -> length w = M -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S q) + p4 (S (S q)) * m))%Z -> AOffOut q M hb w G n g l rr.
Proof using Hk0 Hkj Hq HjM Hsz Hx4 Hdj Hwj Hlo Hhi.
  intros Hw Lw H1 HG Hg ET.
  set (T := x + 2 * p4 (S q) + p4 (S (S q)) * m) in *.
  assert (HS : StageG q M x 0 q M T m).
  { unfold StageG, T. change (p4 0) with 1. rewrite N.mul_1_l. repeat split; try lia; assumption. }
  destruct (cl_fromG q M k0 jw 0 x ltac:(lia) Hkj Hq HjM Hsz Hx4 Hdj
              ltac:(cbn [N.of_nat]; rewrite N.pow_0_r, N.mul_1_l, Nat.add_0_r; exact Hwj)
              0 q M T m HS ltac:(lia) ltac:(lia)) as [HC (u0 & Hu0 & EZ)].
  pose proof (abs_CL q M T w G ltac:(lia) ltac:(lia) HG ET HC) as HA. rewrite EZ in HA.
  destruct (abs_run _ _ _ _ _ _ HA hb l n (Dd *> [S0]^^(N.to_nat g) *> rr) Hw Lw ltac:(lia) H1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & R).
  rewrite dtsN_length in LZ.
  set (u := u0 ++ repCA (k0 - 1)) in *.
  assert (Lu : length u = (M + q - 3)%nat) by (rewrite length_app in LZ; cbn [length] in LZ; lia).
  assert (Hu : NF u) by (apply NF_app; split; [exact Hu0 | apply NF_repCA]).
  assert (HE : okG (wEof hb u)).
  { unfold u. replace (k0 - 1)%nat with (S (k0 - 2)) by lia. apply okG_wE; [exact Hu0|].
    unfold u in Lu. rewrite length_app, repCA_length in Lu.
    pose proof (LpN_ge (2 * (k0 - 2) + 6)) as B1.
    assert (Hle : (k0 <= 2 * (k0 - 2) + 6)%nat) by lia.
    pose proof (p4_le k0 (2 * (k0 - 2) + 6)%nat Hle) as B2.
    assert (N.of_nat (length u0 + 2) <= N.of_nat (M + q)) by lia. clear - B1 B2 H Hsz. lia. }
  assert (Hn1 : 62 <= N.of_nat n1).
  { pose proof (cellsW_le3 (u ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    rewrite (absQ_G q _ ltac:(lia)) in Q. pose proof (qK_ge (q - 1)) as B2.
    assert (Hle : (k0 <= q - 1)%nat) by lia. pose proof (p4_le k0 (q - 1)%nat Hle) as B3.
    assert (H4 : 4 <= N.of_nat (M + q)) by lia.
    clear - B B2 B3 Q Hsz H4. lia. }
  pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu HE Hn1 Hg) as R3.
  rewrite Nat2N.id in R3. replace (length u + 6)%nat with (M + q + 3)%nat in R3 by lia.
  exists u, (N.of_nat n1 + 9).
  split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|]. split; [exact EvZ|]. split.
  - pose proof (cells_wE hb u Hu) as EC. clear - EC Q. lia.
  - eapply evstep_progress_trans; [exact R|]. exact R3.
Qed.
End Off.
Definition EvEo (q M : nat) (h T0 : Z) : Z :=
  ((30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T0 - 76) / 15)%Z.
Theorem aoff_value q M hb w u G (n : nat) nE : (1 <= q)%nat -> (3 <= M + q)%nat -> NF u ->
  length u = (M + q - 3)%nat -> okG (wEof hb u) ->
  Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN q) ->
  nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN q) + 7 + N.of_nat (hdd hb) ->
  let T0 := (Ev w - Z.of_N (G - 2))%Z in
  let h := Z.of_nat (hdd hb) in
  let PE := (M + q + 3)%nat in
  Ev (wEof hb u) = EvEo q M h T0 /\
  (5 + 3 * Z.of_N (idx (wEof hb u)) + Z.of_N nE =
   Ev (wEof hb u) + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (qK (q - 1)) + h + 2 * Z.of_nat PE + 16)%Z /\
  idx (wEof hb u) < LpN PE /\
  Z.of_N (usedFN (FE PE tE) (idx (wEof hb u)) (idx (wEof hb u))) =
    (Ev (wEof hb u) + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z /\
  (3 * Z.of_N (idx (wEof hb u)) = Ev (wEof hb u) + Z.of_N (cellsW (wEof hb u)) + 2 * Z.of_nat PE)%Z.
Proof.
  intros Hq HMq Hu Lu HE EZ EQ T0 h PE.
  pose proof (Ev_wE hb u Hu) as EE. rewrite EZ in EE.
  pose proof (absT_closed q (Ev w) G Hq) as EA. fold T0 in EA.
  pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite wE_length, Lu in I3.
  destruct (okG_blk _ HE) as (_ & Hlt & Hb). rewrite wE_length, Lu in Hlt, Hb.
  replace (M + q - 3 + 6)%nat with PE in * by (unfold PE; lia).
  assert (V1 : (15 * Ev (wEof hb u) =
                30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T0 - 76)%Z).
  { rewrite Lu in EE. replace (S (M + q - 3)) with (M + q - 2)%nat in EE by lia.
    fold h in EE. clearbody T0 h. clear - EE EA.
    set (a := (4 ^ Z.of_nat q)%Z) in *. set (b := (16 ^ Z.of_nat q)%Z) in *. set (c := (4 ^ Z.of_nat (M + q - 2))%Z) in *.
    set (A := absT (Ev w) G (dtsN q)) in *. set (aT := (a * T0)%Z) in *.
    replace (15 * a * T0)%Z with (15 * aT)%Z in EA by (unfold aT; ring).
    replace (480 * a * T0)%Z with (480 * aT)%Z by (unfold aT; ring).
    set (ch := (c * (h + 1))%Z) in *.
    replace (2048 * c * (h + 1))%Z with (2048 * ch)%Z in EE by (unfold ch; ring).
    replace (30720 * (h + 1) * c)%Z with (30720 * ch)%Z by (unfold ch; ring).
    clearbody a b c A aT ch. lia. }
  assert (EE' : Ev (wEof hb u) = EvEo q M h T0).
  { unfold EvEo. apply Z.div_unique_exact; [lia|]. rewrite <- V1. reflexivity. }
  split; [exact EE'|]. split.
  - rewrite (absQ_G q G Hq) in EQ. fold h. unfold PE in *. clear - I3 EQ. lia.
  - split; [exact Hlt|]. split; [rewrite (psiE_life _ _ Hlt), Hb; reflexivity|]. clear - I3. lia.
Qed.
Theorem aoff_ovf q M hb w G (n : nat) g l K rr : (1 <= q)%nat -> (3 <= M + q)%nat ->
  AOffOut q M hb w G n g (ls l K) rr ->
  let PE := (M + q + 3)%nat in
  let h := Z.of_nat (hdd hb) in
  let EvE := EvEo q M h (Ev w - Z.of_N (G - 2)) in
  let a := (EvE + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (qK (q - 1)) + h + 2 * Z.of_nat PE + 16)%Z in
  let life := (EvE + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  (life + Z.of_nat (cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) n (reg hb w)
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE))))
         (WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) *> rr).
Proof.
  intros Hq HMq (u & nE & Hu & Lu & HE & EZ & EQ & R) PE h EvE a life Hroom.
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (V1 & V2 & Hlt & V3 & _).
  cbv zeta in V1, V2, Hlt, V3. fold h in V1, V2. fold PE in V2, Hlt, V3, R. fold EvE in V1.
  rewrite V1 in V2, V3.
  set (rho := idx (wEof hb u)) in *.
  exists (N.to_nat rho), (N.to_nat nE).
  split; [unfold a; lia|].
  eapply progress_trans; [exact R|].
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EP. rewrite N2Nat.id in EP. rewrite EP. cbn [phiF fst].
  pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EU. rewrite N2Nat.id in EU.
  assert (Hr' : (N.to_nat rho < Lp PE)%nat) by (rewrite LpN_eq in Hlt; lia).
  pose proof (bc_ovf_x PE (N.to_nat rho) l K (N.to_nat nE)
                (Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) rr Hr') as R2.
  replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + cOv PE + Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE)))%nat
    with (N.to_nat (g - 4)) in R2 by (unfold life in *; lia).
  exact R2.
Qed.
Theorem aoff_pass q M hb w G (n : nat) g l c V Yr R : (1 <= q)%nat -> (3 <= M + q)%nat ->
  AOffOut q M hb w G n g l (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) ->
  let PE := (M + q + 3)%nat in
  let h := Z.of_nat (hdd hb) in
  let Y := (EvEo q M h (Ev w - Z.of_N (G - 2)) - (Z.of_N g - 4))%Z in
  (0 <= Y)%Z -> Z.to_N Y mod 4 = 0 -> Z.to_N Y < 4 ^ N.of_nat (S PE) -> okW (lowW (Z.to_N Y) PE) ->
  5 <= g -> dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  let wJ := lowW (Z.to_N Y) PE in
  exists s K' cnt, stk (dg wJ) = s :: K' /\
    (Z.of_nat cnt + Z.of_N (cellsW wJ) =
     Z.of_nat n + Z.of_N (cellsW w) + Z.of_N (absQ G (dtsN q)) + Z.of_N g + h + 6)%Z /\
    cfgR l n (reg hb w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q))
         (Dd *> [S0]^^(N.to_nat g) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R)))
      -[tm]->+
    cfgR (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; cnt])) 2 Yr (tc tE *> R).
Proof.
  intros Hq HMq (u & nE & Hu & Lu & HE & EZ & EQ & R1) PE h Y HY0 HY4 HYlt HYok Hg Hd wJ.
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (EE & _ & Hlt & _ & I3).
  cbv zeta in EE, Hlt, I3. fold h in EE. fold PE in Hlt, I3, R1.
  assert (LE : length (wEof hb u) = PE) by (rewrite wE_length, Lu; unfold PE; lia).
  set (rho := idx (wEof hb u)) in *.
  pose proof (psiE_G PE _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  assert (EY : (Z.of_N (Z.to_N Y) = psi (FE PE tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat PE + 8))%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Y. lia. }
  destruct (pass_numE PE rho (g - 4) (Z.to_N Y) l (N.to_nat nE) c V Yr R ltac:(unfold PE; lia) ltac:(lia) ltac:(lia)
              EY HY4 HYlt HYok Hd) as (Hle & s & K' & Es & R2).
  fold wJ in Hle, Es, R2.
  exists s, K', (3 + (3 * N.to_nat (rho - valW wJ) + N.to_nat nE))%nat.
  split; [exact Es|]. split.
  - pose proof (NF_lowW (Z.to_N Y) PE) as HnJ. fold wJ in HnJ.
    pose proof (okW_okG _ HYok) as HGJ. fold wJ in HGJ.
    pose proof (idx3 _ (okG_fex _ HGJ)) as I3J. unfold idx in I3J. rewrite (fex_NF _ HnJ), N.sub_0_r in I3J.
    assert (LJ : length wJ = PE) by apply lowW_length. rewrite LJ in I3J.
    assert (EvJ : Ev wJ = Y).
    { rewrite (Ev_NF _ HnJ). pose proof (Tv_lowW (Z.to_N Y) PE) as E. fold wJ in E.
      rewrite HY4, (N.mod_small _ _ HYlt) in E. lia. }
    rewrite EvJ in I3J. rewrite EE in I3. unfold Y in I3J. fold h. clear - I3 I3J EQ Hle Hg. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
