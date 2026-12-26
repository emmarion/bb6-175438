From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3d31_orbit lin3e16_turn lin3s7_blk lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d31_child lin3r13_psi lin3e13_turn lin3e16_pi lin3e16_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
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
