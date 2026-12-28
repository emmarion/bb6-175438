(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c1_to_s8_bor c2_to_c9_glue c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi
 e12_to_e12_place e19_to_e29_pass e9_to_e16_pi m3_to_s6_dd r2_to_r6_sym r_to_t_count s_frame_to_shed.
From L3 Require lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c4_gap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Lemma roundT_c_le4 X T Y T' c : roundT X T = Some (Y, T', c) -> c <= 4.
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |]; [| |discriminate].
  - destruct (walk K W'); [|discriminate]. inversion H; subst. lia.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W'); [|discriminate]. inversion H; subst.
    destruct T; cbn [endT] in He; try (inversion He; subst; lia);
    destruct K as [|t K]; try discriminate;
    destruct (3 <=? t); try (inversion He; subst; lia);
    destruct (t =? 2); try discriminate; destruct K as [|s K]; try discriminate; inversion He; subst; lia.
Qed.
Lemma usedF_succ F s k : famOK F -> s <= maxS F -> k < s -> exists c,
  roundT (fst (encF F (s - k))) (snd (encF F (s - k))) = Some (fst (encF F (s - S k)), snd (encF F (s - S k)), c) /\
  usedF F s (S k) = usedF F s k + c /\ c <= 4.
Proof.
  intros HF Hs Hk. destruct (phiF_step F HF (s - k) ltac:(lia)) as [c Hc].
  replace (s - k - 1) with (s - S k) in Hc by lia. exists c. split; [exact Hc|].
  pose proof (roundT_cells _ _ _ _ _ Hc) as HC.
  pose proof (usedF_eq F s k HF Hs ltac:(lia)) as E1. pose proof (usedF_eq F s (S k) HF Hs ltac:(lia)) as E2.
  unfold cellsF in E1, E2. split; [lia|]. exact (roundT_c_le4 _ _ _ _ _ Hc).
Qed.
Lemma usedF_0 F s : famOK F -> s <= maxS F -> usedF F s 0 = 0.
Proof. intros HF Hs. pose proof (usedF_eq F s 0 HF Hs ltac:(lia)). replace (s - 0) with s in H by lia. lia. Qed.
Definition phiX (F : fam) (s : nat) := enc (fst (phiF F s)).
Definition phiT (F : fam) (s : nat) := snd (phiF F s).
Theorem gap_end F s G l0 n r : famOK F -> s <= maxS F -> usedF F s s + usedEnd F <= G ->
  exists t, S s <= t /\
  cfgR l0 n (phiX F s) (tc (phiT F s) *> [S0]^^G *> r) -[tm]->> t /
  cfgR l0 (3 * S s + n) (enc (fst (endF F))) (tc (snd (endF F)) *> [S0]^^(G - usedF F s s - usedEnd F) *> r).
Proof.
  intros HF Hs HG. unfold phiX, phiT.
  destruct (phi_life_end F s (G - usedF F s s - usedEnd F) l0 n r HF Hs) as [t [Ht H]].
  exists t. split; [exact Ht|].
  replace (usedF F s s + usedEnd F + (G - usedF F s s - usedEnd F)) with G in H by lia. exact H.
Qed.
Lemma ovf_pp_wipe' l K n Y' r :
  cfgR (ls l K) n (Tp :: Tp :: T1 :: Y') r -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S n)) ([S1;S1;S1;S1;S1;S1;S1] *> rs Y' r).
Proof. exact (lin3w_episodes.ovf_pp_wipe l K n Y' r). Qed.
Definition WP (P : nat) : list nat := dg (blk P (Lp P - 1)) ++ [0].
Theorem gap_ovf_debris P T s G l K n r : T = tE \/ T = t1 -> s <= Lp P - 1 ->
  usedF (FE P T) s s + usedEnd (FE P T) <= G ->
  cfgR (ls l K) n (enc (phiE P s)) (tc T *> [S0]^^G *> r) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 * S s + n)))
    ([S1;S1;S1;S1;S1;S1;S1] *> rs (enc (WP P)) (tc T *> [S0]^^(G - usedF (FE P T) s s - usedEnd (FE P T)) *> r)).
Proof.
  intros HT Hs HG.
  destruct (gap_end (FE P T) s G (ls l K) n r HT Hs HG) as [t [Ht H]].
  cbn [phiX phiT phiF fst snd endF] in H.
  eapply evstep_progress_trans; [exact (without_counter _ _ _ _ H)|].
  change (enc (3 :: dg (blk P (Lp P - 1)) ++ [0])) with (Tp :: Tp :: T1 :: enc (WP P)).
  apply ovf_pp_wipe'.
Qed.
End lin3c4_gap.

Module lin3e16_chk.
Definition U16c (P0 uf : nat) : Z := (lin3s9_uo.UoQ P0 + lin3s6_kd.KdC P0 + Z.of_nat uf)%Z.
Lemma U16c_eq P0 uf : U16c P0 uf = (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z.
Proof. unfold U16c. rewrite lin3s9_uo.UoQ_eq, lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. reflexivity. Qed.
End lin3e16_chk.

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

Module lin3e21_pass.
Import lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3r13_psi lin3e13_turn lin3e16_child lin3e16_res lin3r14_win lin3s7_blk lin3s7_cells
 lin3r20_jumpc lin3e17_word lin3e19_land lin3e19_head lin3e19_can lin3e19_cert.
Local Open Scope N_scope.
Definition fR (b : nat) : ps := match b with O => pD | _ => pB end.
Definition chW (h : nat) (w : list ps) : list ps := rpf f0 h w.
Definition chB (h : nat) (w : list ps) : list ps := rpf fR h w.
Lemma NF_fR v b : NF (rpf fR b v).
Proof. rewrite rpf_split. apply NF_app. split; [apply NF_rpu|]. constructor; [destruct (lastb b v); reflexivity|constructor]. Qed.
Lemma rnd_chW h w : NF w -> (h <= 1)%nat -> rnd (chW h w) = (chB h w, false, true).
Proof.
  intros Hn Hh. unfold chW, chB. rewrite !rpf_split. unfold rnd. apply (rndc_NF_nc _ (NF_rpu w h)).
  pose proof (lastb_le1 w h Hn Hh) as Hk. destruct (lastb h w) as [|[|k]]; [reflexivity|reflexivity|lia].
Qed.
Lemma Tv_fR v b : (b <= 1)%nat -> NF v -> Tv (rpf fR b v) + 4 = Tv (rpf f0 b v).
Proof.
  intros Hb Hn. rewrite !rpf_split, !Tv_app. cbn [length Tv].
  pose proof (lastb_le1 v b Hn Hb) as H. destruct (lastb b v) as [|[|k]]; [| |lia]; cbn; lia.
Qed.
Lemma chB_length h w : length (chB h w) = S (length w).
Proof. apply rpf_length. Qed.
Definition s0N (P : nat) : N := 2 * LpN P - 2.
Theorem pass_num P (g Y : N) : (1 <= P)%nat -> 1 <= g ->
  (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N g + (4 * Z.of_nat P + 9))%Z ->
  Y mod 4 = 0 -> Y < 2 * p4 (S P) -> okW (lowW Y P) ->
  let h := hOf P Y in let w := lowW Y P in let s' := valW w + offO P h in
  s' <= s0N P /\ (h = 0 \/ h = 1) /\
  PassOK P (N.to_nat g) (3 + (3 * N.to_nat (s0N P - s') + 2)) (chW (N.to_nat h) w).
Proof.
  intros HP Hg EY H4 Hlt Hok h w s'.
  destruct (dec_val P Y H4 Hlt) as [Hh ETv]. fold h in Hh, ETv. fold w in ETv.
  pose proof (NF_lowW Y P) as Hn. fold w in Hn. pose proof (lowW_length Y P) as Hl. fold w in Hl.
  assert (Hv : 1 <= valW w).
  { apply valW_NF_pos; [exact Hn|]. intro E. rewrite E in Hl. cbn in Hl. lia. }
  assert (HS : OSt P h w s').
  { unfold OSt. split; [exact Hh|]. split; [exact Hok|]. split; [apply fzl_NF; exact Hn|]. split; [exact Hl|].
    split; [exact HP|]. split; [exact Hv|reflexivity]. }
  destruct (OSt_facts _ _ _ _ HS) as (Hs2 & _ & _ & _ & _ & Hphi & Hpsi).
  rewrite (nfrz_NF _ Hn) in Hpsi.
  assert (HsL : s0N P <= 2 * LpN P) by (unfold s0N; lia).
  assert (Epsi : (psi (FO P tE) s' = psi (FO P tE) (s0N P) - Z.of_N g)%Z) by lia.
  destruct (OSt_land P (s0N P) h w s' g HsL HS Hg Epsi) as [Hle Hu].
  split; [exact Hle|]. split; [exact Hh|].
  assert (Hh1 : (N.to_nat h <= 1)%nat) by lia.
  set (hn := N.to_nat h) in *.
  assert (HD : Forall (fun x => (x <= 1)%nat) (hn :: dg w)) by (constructor; [exact Hh1 | apply dg_le1; exact Hn]).
  destruct (stk (hn :: dg w)) as [|s K'] eqn:Est.
  { apply (f_equal (@length nat)) in Est. unfold stk in Est. rewrite length_rev, length_map in Est. cbn in Est. lia. }
  unfold PassOK. exists (s0N P - s'), 0%nat, (enc (hn :: dg w ++ [0%nat])), s, (K' ++ [3%nat]).
  split; [fold (s0N P); clear;lia|]. split; [lia|]. split; [fold (s0N P); rewrite Hu; (clear;lia)|].
  split.
  { fold (s0N P). replace (s0N P - (s0N P - s')) with s' by (clear - HP Hle Hv h s' w;lia). rewrite Hphi. reflexivity. }
  split.
  { change (hn :: dg w ++ [0%nat]) with ((hn :: dg w) ++ [0%nat]).
    rewrite psweep_01 by (apply Forall_app; split; [exact HD | repeat constructor]).
    rewrite stk_snoc, Est. reflexivity. }
  split; [|reflexivity].
  cbn [lin3d31_child.keyE lin3c9_glue.c7toks app].
  unfold chK, chD, chW. rewrite (dg_rp w hn Hn Hh1).
  replace (1%nat :: (hn :: dg w ++ [0%nat]) ++ [0%nat]) with ((1%nat :: hn :: dg w) ++ [0%nat; 0%nat])
    by (cbn [app]; rewrite <- app_assoc; reflexivity).
  replace ((1%nat :: hn :: dg w) ++ [0%nat; 0%nat]) with (((1%nat :: hn :: dg w) ++ [0%nat]) ++ [0%nat])
    by (rewrite <- app_assoc; reflexivity).
  rewrite !stk_snoc.
  change (1%nat :: hn :: dg w) with ([1%nat] ++ (hn :: dg w)).
  unfold stk in *. rewrite map_app, rev_app_distr, Est. reflexivity.
Qed.
Theorem chunk_num P (Y : N) : (1 <= P)%nat -> Y mod 4 = 0 -> Y < 2 * p4 (S P) ->
  let h := N.to_nat (hOf P Y) in let w := lowW Y P in let B := chB h w in
  rnd (chW h w) = (B, false, true) /\ NF B /\ length B = S P /\ Tv B + 2 * Y + 8 = 4 * p4 (S P) /\
  (okW B -> B = blk (S P) (N.to_nat (valW B)) /\ (N.to_nat (valW B) < Lp (S P))%nat /\
            cE (S P) (valW B) = (Z.of_N (sD B) + 4 * Z.of_nat P + 12)%Z /\
            (3 * Z.of_N (valW B) = Z.of_N (Tv B) + Z.of_N (sD B))%Z).
Proof.
  intros HP H4 Hlt h w B.
  destruct (dec_val P Y H4 Hlt) as [Hh ETv]. fold w in ETv.
  pose proof (NF_lowW Y P) as Hn. fold w in Hn. pose proof (lowW_length Y P) as Hl. fold w in Hl.
  assert (Hh1 : (h <= 1)%nat) by (unfold h; lia).
  split; [apply rnd_chW; assumption|]. split; [apply NF_fR|]. split; [unfold B; rewrite chB_length, Hl; reflexivity|].
  split.
  { pose proof (Tv_fR w h Hh1 Hn) as T1. pose proof (Tv_rp w h Hn Hh1) as T2. rewrite Hl in T2.
    unfold B, chB. unfold hvO in ETv. fold (p4 (S P)) in ETv.
    assert (Eh : N.of_nat h = hOf P Y) by (unfold h; lia). rewrite Eh in T2.
    set (Q := p4 (S P)) in *. clearbody Q. destruct Hh as [Hh|Hh]; rewrite Hh in *; lia. }
  intro Hok. destruct (okW_blk B Hok) as [Hv Hb].
  assert (LB : length B = S P) by (unfold B; rewrite chB_length, Hl; reflexivity). rewrite LB in Hv, Hb.
  pose proof (T_rel B) as TR.
  split; [rewrite <- blkN_eq, N2Nat.id; symmetry; exact Hb|].
  split; [rewrite LpN_eq in Hv; lia|].
  assert (HE : ESt (S P) B (valW B)).
  { unfold ESt. split; [exact Hok|]. split; [apply fzl_NF, NF_fR|]. split; [exact LB|]. split; [lia|reflexivity]. }
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi).
  assert (Z0 : nfrz B = 0) by (apply nfrz_NF, NF_fR). rewrite Z0 in Hpsi.
  rewrite psiE_cells in Hpsi. split; lia.
Qed.
Definition WRof (w : list ps) : list ps := match w with x :: v => rpf fR (plo x) v | [] => [] end.
Lemma okW_WR Y n j h : (1 <= j)%nat -> (j <= n)%nat -> w0okB (WRof (lowW Y j)) = true -> 4 * N.of_nat (S n) + 7 <= p4 j ->
  okW (chB h (lowW Y n)).
Proof.
  intros Hj Hjn Hb Hs.
  destruct (lowW_hi (n - j) j Y) as [u Eu]. replace (n - j + j)%nat with n in Eu by lia.
  destruct j as [|m]; [lia|]. rewrite lowW_S in Eu, Hb.
  set (y := pairOf ((Y / p4 (S m)) mod 4)) in *. set (v2 := lowW Y m) in *.
  assert (EB : chB h (lowW Y n) = rpu h (u ++ [y]) ++ WRof (y :: v2)).
  { unfold chB. rewrite Eu. replace (u ++ y :: v2) with ((u ++ [y]) ++ v2) by (rewrite <- app_assoc; reflexivity).
    rewrite rpf_app, lastb_snoc. reflexivity. }
  rewrite EB.
  destruct (WRof (y :: v2)) as [|z r] eqn:EW; [discriminate|]. cbn [w0okB] in Hb. apply andb_prop in Hb as [Hz Hok].
  assert (NFw : NF (rpu h (u ++ [y]) ++ z :: r)) by (rewrite <- EW; apply NF_app; split; [apply NF_rpu | apply NF_fR]).
  apply okW_crit.
  - apply NF_rpu.
  - exact (okb_ok _ Hok).
  - intro E. subst z. discriminate.
  - assert (Lr : S (length r) = S m).
    { pose proof (f_equal (@length ps) EW) as L. cbn [WRof length] in L. rewrite rpf_length in L. unfold v2 in L.
      rewrite lowW_length in L. lia. }
    rewrite Lr.
    pose proof (sD_NF_bnd _ NFw) as B.
    assert (LL : length (rpu h (u ++ [y]) ++ z :: r) = S n).
    { rewrite <- EB. rewrite chB_length, lowW_length. reflexivity. }
    rewrite LL in B. lia.
Qed.
Definition passB (P j : nat) (y : N) : bool :=
  (y mod 4 =? 0) && Nat.leb 1 j && Nat.leb j P && (4 * N.of_nat (S P) + 7 <=? p4 j)
  && negb ((y / p4 j) mod 4 =? 3) && okb (lowW y j) && w0okB (WRof (lowW y j)).
Theorem pass_win P j (g Y : N) : (1 <= P)%nat -> 1 <= g ->
  (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N g + (4 * Z.of_nat P + 9))%Z ->
  Y < 2 * p4 (S P) -> passB P j (Y mod p4 (S j)) = true ->
  let h := hOf P Y in let w := lowW Y P in let s' := valW w + offO P h in let B := chB (N.to_nat h) w in
  s' <= s0N P /\
  PassOK P (N.to_nat g) (3 + (3 * N.to_nat (s0N P - s') + 2)) (chW (N.to_nat h) w) /\
  rnd (chW (N.to_nat h) w) = (B, false, true) /\ Tv B + 2 * Y + 8 = 4 * p4 (S P) /\
  B = blk (S P) (N.to_nat (valW B)) /\ (N.to_nat (valW B) < Lp (S P))%nat /\
  cE (S P) (valW B) = (Z.of_N (sD B) + 4 * Z.of_nat P + 12)%Z /\
  (3 * Z.of_N (valW B) = Z.of_N (Tv B) + Z.of_N (sD B))%Z.
Proof.
  intros HP Hg EY Hlt HW h w s' B. unfold passB in HW.
  repeat (apply andb_prop in HW as [HW ?]).
  match goal with
  | H1 : w0okB _ = true, H2 : okb _ = true, H3 : negb _ = true, H4 : (_ <=? p4 j) = true, H5 : Nat.leb j P = true,
    H6 : Nat.leb 1 j = true |- _ => rename H1 into WR, H2 into WY, H3 into DY, H4 into Hs, H5 into HjP, H6 into Hj1
  end.
  apply N.eqb_eq in HW. apply Nat.leb_le in Hj1, HjP. apply N.leb_le in Hs. apply negb_true_iff, N.eqb_neq in DY.
  rewrite mod4_low in HW.
  rewrite <- lin3r20_jumpc.lowW_mod in WY, WR. rewrite (digit_mod Y j (S j) (Nat.lt_succ_diag_r j)) in DY.
  assert (Hs4 : 4 * N.of_nat P + 7 <= p4 j) by (clear - Hs; lia).
  assert (HokJ : okW (lowW Y P)) by (apply (okW_low Y P j Hj1 HjP DY (okb_ok _ WY) Hs4)).
  destruct (pass_num P g Y HP Hg EY HW Hlt HokJ) as (H1 & _ & H2). fold h w s' in H1, H2.
  destruct (chunk_num P Y HP HW Hlt) as (C1 & _ & _ & C4 & C5). fold h w in C1, C4, C5. fold B in C1, C4, C5.
  pose proof (okW_WR Y P j (N.to_nat h) Hj1 HjP WR Hs) as HokB. fold w in HokB. fold B in HokB.
  destruct (C5 HokB) as (D1 & D2 & D3 & D4).
  repeat split; assumption.
Qed.
Lemma passB_mod4 P j Y : passB P j (Y mod p4 (S j)) = true -> Y mod 4 = 0.
Proof.
  unfold passB. intro HW. repeat (apply andb_prop in HW as [HW _]). apply N.eqb_eq in HW. rewrite mod4_low in HW. exact HW.
Qed.
Lemma chB_low P Y : (1 <= P)%nat -> Y mod 4 = 0 -> Y < 2 * p4 (S P) ->
  chB (N.to_nat (hOf P Y)) (lowW Y P) = lowW (4 * p4 (S P) - 8 - 2 * Y) (S P).
Proof.
  intros HP H4 Hlt. destruct (chunk_num P Y HP H4 Hlt) as (_ & Hn & Hl & ET & _).
  set (B := chB (N.to_nat (hOf P Y)) (lowW Y P)) in *.
  replace (4 * p4 (S P) - 8 - 2 * Y) with (Tv ([] ++ B)) by (cbn [app]; lia).
  symmetry. apply lowW_eq; assumption.
Qed.
End lin3e21_pass.

Module lin3e19_cycle.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e13_turn
 lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e18_cycle lin3e19_cert.
Section Reservoir.
Variables (P0 h : nat) (c : Z).
Variables (c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Let F := FF P0.
Let cEc := debc P0.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : 30 * cr = 22185 * (30 * F - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc cEc 0.
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Hypothesis HU0 : 0 <= U16 P0.
Hypothesis HP0 : (2 <= P0)%nat.
Hypothesis Hdeb : debB P0 = true.
Definition qY (rhoa : nat) : Z := 87 * Z.of_nat rhoa + 6 * c1 - 2 * kc + kp + 8 * Z.of_nat Pb + 12.
Lemma chunk_Y Wa rhoa na Wb rhob nb :
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  2 * (psi (FE Pb tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat Pb + 8)) = qY rhoa.
Proof.
  intros (_ & _ & Ena & _) (_ & _ & _ & Ekc) Erb. fold Pb in Ekc.
  rewrite psiE_cells, Ekc, !nat_N_Z. unfold qY. lia.
Qed.
Theorem e19_cert k0 j Wa rhoa na Wb rhob nb :
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  0 <= qY rhoa -> qY rhoa <= 5 * 4 ^ Z.of_nat Pb ->
  winB Pb k0 j (Z.to_N (qY rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  exists ct sf inc, lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) /\
                    (sf <= 2 * LpN (S P))%N.
Proof.
  intros Ha Hb Erb Hq0 Hq5 HWn.
  pose proof (chunk_Y _ _ _ _ _ _ Ha Hb Erb) as EY.
  destruct Hb as (_ & Hrb & _ & _). fold Pb in Hrb.
  destruct (debB_spec P0 Hdeb) as (Yd & Ed & EYd).
  set (Yz := psi (FE Pb tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat Pb + 8)) in *.
  assert (Eq2 : qY rhoa / 2 = Yz) by (rewrite <- EY, Z.mul_comm; apply Z.div_mul; lia).
  rewrite Eq2 in HWn.
  assert (HY0 : 0 <= Yz) by lia.
  replace (S P) with (2 * P0 + 3)%nat by (unfold P; lia).
  apply (cert_num P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) (debc P0) Yd (Z.to_N Yz) k0 j HP0); try assumption.
  - rewrite LpN_eq. unfold Pb in Hrb. clear - Hrb. lia.
  - clear. lia.
  - rewrite Z2N.id by exact HY0. reflexivity.
  - apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id, N2Z.inj_pow, nat_N_Z by exact HY0. change (Z.of_N 2) with 2.
    change (Z.of_N 5) with 5. change (Z.of_N 4) with 4. fold Pb. clear - EY Hq5. lia.
Qed.
Theorem e19_cycle k0 j Wa rhoa na Wb rhob nb lb K0 Ke W0 r0 (rz : list Z) X0 Xs xm x0 :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  Z.of_nat rhoa = 256 * x0 + 17 * c1 -> x0 = 256 * xm + 17 * c1 ->
  0 <= qY rhoa -> qY rhoa <= 5 * 4 ^ Z.of_nat Pb ->
  winB Pb k0 j (Z.to_N (qY rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] ->
  TrG P h c cr rz -> 30 * hd 0 rz = R30 P0 c1 kp kc cEc xm -> 30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0 ->
  Z.of_N (RloN P) <= cr + hd 0 rz ->
  1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0 rz + cr) + cr)
    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr) ->
  exists ct sf inc,
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) /\
  (sf <= 2 * LpN (S P))%N /\
  let gz := Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 P0 in
  let r' := gz - Z.of_N (bOf (S P) sf) in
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
  intros HKe HW0 Ha Hb Erb Era Ex0 Hq0 Hq5 HWn HX0 EXs Hrz HT E30 EL30 Hlo Hcap.
  destruct (e19_cert k0 j _ _ _ _ _ _ Ha Hb Erb Hq0 Hq5 HWn) as (ct & sf & inc & HC & Hsf).
  exists ct, sf, inc. split; [exact HC|]. split; [exact Hsf|].
  pose proof (e18_cycle P0 h c c1 kp kc cEc HL HW cr Hcr Hres HU0 Wa rhoa na Wb rhob nb ct sf inc lb K0 Ke W0 r0 rz X0 Xs xm x0
                HKe HW0 Ha Hb Erb Era Ex0 HC Hsf HX0 EXs Hrz HT E30 EL30 Hlo) as X.
  cbv zeta in X |- *. exact (X Hcap).
Qed.
End Reservoir.
End lin3e19_cycle.

Module lin3e21_res.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_phi lin3r13_psi lin3e16_child lin3e16_res lin3s7_blk lin3e19_land lin3e19_can lin3e19_cert
 lin3e21_pass.
Local Open Scope N_scope.
Definition Cz (P : nat) : Z := (3 * Z.of_N (s0N P) - cO P (s0N P) + 4 * Z.of_nat P + 9)%Z.
Definition Cn (P : nat) : N := Z.to_N (Cz P).
Section Res.
Variables (P j : nat) (d G0 : N) (n : nat) (kc : Z).
Fixpoint gk (k : nat) : N := match k with O => G0 | S k' => 16 * gk k' + d end.
Definition Yk (k : nat) : N := Cn P - gk k.
Let M : N := p4 (S j).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HC : (0 <= Cz P)%Z.
Hypothesis HG0 : 1 <= G0.
Hypothesis Hdiv : (15 * G0 + d) mod M = 0.
Hypothesis Hmax : gk n <= Cn P.
Hypothesis Hlt : Cn P - G0 < 2 * p4 (S P).
Hypothesis Hwin : passB P j ((Cn P - G0) mod M) = true.
Set Default Proof Using "All".
Lemma gk_S k : gk k <= gk (S k).
Proof. cbn [gk]. lia. Qed.
Lemma gk_le k k' : (k <= k')%nat -> gk k <= gk k'.
Proof. induction 1 as [|k' _ IH]; [lia|]. pose proof (gk_S k'). lia. Qed.
Lemma gk_mod k : exists t u, gk k = G0 + t * M /\ 15 * gk k + d = u * M.
Proof.
  induction k as [|k (t & u & E1 & E2)].
  - pose proof (proj1 (N.Lcm0.mod_divide _ _) Hdiv) as [u Eu]. exists 0, u. cbn [gk]. split; [lia|exact Eu].
  - exists (t + u), (16 * u). cbn [gk]. split; (clear - E1 E2 HG0 HP Hdiv M;nia).
Qed.
Lemma sub_mod (x t : N) : t * M <= x -> (x - t * M) mod M = x mod M.
Proof.
  intro H. rewrite <- (N.Div0.mod_add (x - t * M) t M). f_equal. clear - H HG0 HP Hdiv M;lia.
Qed.
Lemma Yk_mod k : (k <= n)%nat -> Yk k mod M = (Cn P - G0) mod M.
Proof.
  intro Hk. destruct (gk_mod k) as (t & _ & E & _). pose proof (gk_le k n Hk) as Hle.
  unfold Yk. rewrite E. replace (Cn P - (G0 + t * M)) with (Cn P - G0 - t * M) by lia.
  apply sub_mod. lia.
Qed.
Lemma Yk_Z k : (k <= n)%nat ->
  (Z.of_N (Yk k) = psi (FO P tE) (s0N P) - Z.of_N (gk k) + (4 * Z.of_nat P + 9))%Z.
Proof.
  intro Hk. pose proof (gk_le k n Hk) as Hle. unfold Yk. rewrite N2Z.inj_sub by lia.
  unfold Cn. rewrite Z2N.id by exact HC. unfold Cz. rewrite psiO_cells. lia.
Qed.
Definition hk (k : nat) : nat := N.to_nat (hOf P (Yk k)).
Definition wk (k : nat) : list ps := lowW (Yk k) P.
Definition Wk (k : nat) : list ps := chW (hk k) (wk k).
Definition Bk (k : nat) : list ps := chB (hk k) (wk k).
Definition rk (k : nat) : nat := N.to_nat (valW (Bk k)).
Definition nk (k : nat) : nat := (3 + (3 * N.to_nat (s0N P - (valW (wk k) + offO P (hOf P (Yk k)))) + 2))%nat.
Theorem res_pass k : (k <= n)%nat ->
  PassOK P (N.to_nat (gk k)) (nk k) (Wk k) /\
  rnd (Wk k) = (blk (S P) (rk k), false, true) /\ (rk k < Lp (S P))%nat /\
  Tv (Bk k) + 2 * Yk k + 8 = 4 * p4 (S P) /\
  cE (S P) (N.of_nat (rk k)) = (Z.of_N (sD (Bk k)) + 4 * Z.of_nat P + 12)%Z /\
  (3 * Z.of_nat (rk k) = Z.of_N (Tv (Bk k)) + Z.of_N (sD (Bk k)))%Z.
Proof.
  intro Hk. pose proof (gk_le 0 k ltac:(clear;lia)) as Hge. cbn [gk] in Hge.
  assert (HY : Yk k < 2 * p4 (S P)) by (unfold Yk; lia).
  assert (HWk : passB P j (Yk k mod p4 (S j)) = true) by (fold M; rewrite (Yk_mod k Hk); exact Hwin).
  destruct (pass_win P j (gk k) (Yk k) HP ltac:(clear - HG0 HP Hdiv Hge M;lia) (Yk_Z k Hk) HY HWk) as (_ & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  fold (hk k) in H1, H2, H3, H4, H5, H6, H7. fold (wk k) in H1, H2, H3, H4, H5, H6, H7.
  fold (Wk k) in H1, H2. fold (Bk k) in H2, H3, H4, H5, H6, H7. fold (rk k) in H4, H5.
  split; [exact H1|]. split; [rewrite H2, H4 at 1; reflexivity|]. split; [exact H5|]. split; [exact H3|].
  unfold rk. rewrite N2Nat.id. split; [exact H6|]. rewrite N_nat_Z. exact H7.
Qed.
Theorem res_loop c l0 R :
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P c (map (fun k => N.to_nat (gk k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk k, Wk k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  intro Hd.
  pose proof (e16_loop P c HP Hd (map (fun k => (N.to_nat (gk k), (nk k, Wk k))) (rev (seq 0 (S n)))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (k & <- & Hk). apply in_rev, in_seq in Hk.
  cbn [fst snd]. exact (proj1 (res_pass k ltac:(lia))).
Qed.
Definition Reg (k : nat) : Prop := (Z.of_N (sD (Bk k)) + 4 * Z.of_nat P + 12 = kc)%Z.
Definition kpZ : Z := (3 * kc - 12 * Z.of_nat (S P) - 28)%Z.
Definition V0 : Z := (4 * 4 ^ Z.of_nat (S P) - 8 - 2 * Cz P)%Z.
Definition c1Z : Z := ((2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12)) / 3)%Z.
Theorem res_chunk k : (k <= n)%nat -> Reg k -> lin3e16_turn.Chunk P kpZ kc (Wk k) (rk k) (nk k).
Proof.
  intros Hk HR. destruct (res_pass k Hk) as (H1 & H2 & H3 & _ & H5 & _).
  apply (PassOK_Chunk P _ _ _ _ kc H1 H2 H3). rewrite H5. exact HR.
Qed.
Lemma p4_Z a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem res_rho k : (k <= n)%nat -> Reg k ->
  (3 * Z.of_nat (rk k) = 2 * Z.of_N (gk k) + V0 + kc - 4 * Z.of_nat P - 12)%Z.
Proof.
  intros Hk HR. destruct (res_pass k Hk) as (_ & _ & _ & H4 & _ & H6).
  pose proof (gk_le k n Hk) as Hle.
  assert (EY : (Z.of_N (Yk k) = Cz P - Z.of_N (gk k))%Z).
  { unfold Yk. rewrite N2Z.inj_sub by lia. unfold Cn. rewrite Z2N.id by exact HC. reflexivity. }
  apply (f_equal Z.of_N) in H4. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Z in H4.
  change (Z.of_N 2) with 2%Z in H4. change (Z.of_N 8) with 8%Z in H4. change (Z.of_N 4) with 4%Z in H4.
  unfold Reg in HR. unfold V0. clear - H4 H6 EY HR. lia.
Qed.
Theorem res_orbit k : (S k <= n)%nat -> Reg k -> Reg (S k) ->
  (Z.of_nat (rk (S k)) = 16 * Z.of_nat (rk k) + c1Z)%Z /\
  (3 * c1Z = 2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12))%Z.
Proof.
  intros Hk R1 R2. pose proof (res_rho k ltac:(lia) R1) as E1. pose proof (res_rho (S k) Hk R2) as E2.
  cbn [gk] in E2. rewrite N2Z.inj_add, N2Z.inj_mul in E2. change (Z.of_N 16) with 16%Z in E2.
  set (x := (Z.of_nat (rk (S k)) - 16 * Z.of_nat (rk k))%Z).
  assert (E : (2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12) = x * 3)%Z) by (unfold x; clear - E1 E2; lia).
  assert (Ec : c1Z = x) by (unfold c1Z; rewrite E; apply Z.div_mul; lia).
  rewrite Ec. split; [unfold x; lia | clear - E; lia].
Qed.
Definition Qh (a : nat) : Z := (29 * Z.of_N (gk a) + 2 * Z.of_N d + Cz P - 2 * 4 ^ Z.of_nat (S P))%Z.
Theorem res_qY a : (S a <= n)%nat -> Reg a -> Reg (S a) -> lin3e19_cycle.qY P c1Z kpZ kc (rk a) = (2 * Qh a)%Z.
Proof.
  intros Ha R1 R2. destruct (res_orbit a Ha R1 R2) as [_ Ec]. pose proof (res_rho a ltac:(lia) R1) as E1.
  unfold lin3e19_cycle.qY, Qh, kpZ. unfold V0 in *. rewrite Nat2Z.inj_succ. clear - Ec E1. lia.
Qed.
Lemma Qh_mono a b : (a <= b)%nat -> (Qh a <= Qh b)%Z.
Proof. intro H. pose proof (gk_le a b H). unfold Qh. lia. Qed.
Lemma Qh_mod a : (0 <= Qh 0)%Z -> Z.to_N (Qh a) mod M = Z.to_N (Qh 0) mod M.
Proof.
  intro H0. destruct (gk_mod a) as (t & _ & E & _).
  assert (EQ : Z.to_N (Qh a) = Z.to_N (Qh 0) + (29 * t) * M).
  { apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, !Z2N.id; [| exact H0 | pose proof (Qh_mono 0 a ltac:(lia)); lia].
    unfold Qh. rewrite E. cbn [gk]. rewrite N2Z.inj_add, !N2Z.inj_mul. lia. }
  rewrite EQ. apply N.Div0.mod_add.
Qed.
Section Stack.
Variables (k0 m : nat).
Hypothesis Hm : (S m <= n)%nat.
Hypothesis HReg : forall k, (k <= S m)%nat -> Reg k.
Hypothesis Hq0 : (0 <= Qh 0)%Z.
Hypothesis Hq5 : (2 * Qh m <= 5 * 4 ^ Z.of_nat (S P))%Z.
Hypothesis HwinB : winB (S P) k0 j (Z.to_N (Qh 0) mod M) = true.
Theorem res_e19 a : (a <= m)%nat ->
  lin3e16_turn.Chunk P kpZ kc (Wk a) (rk a) (nk a) /\
  lin3e16_turn.Chunk P kpZ kc (Wk (S a)) (rk (S a)) (nk (S a)) /\
  (Z.of_nat (rk (S a)) = 16 * Z.of_nat (rk a) + c1Z)%Z /\
  (0 <= lin3e19_cycle.qY P c1Z kpZ kc (rk a))%Z /\
  (lin3e19_cycle.qY P c1Z kpZ kc (rk a) <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (lin3e19_cycle.qY P c1Z kpZ kc (rk a) / 2) mod 4 ^ N.of_nat (S j)) = true /\
  ((2 <= a)%nat -> Z.of_nat (rk a) = 256 * Z.of_nat (rk (a - 2)) + 17 * c1Z)%Z /\
  ((4 <= a)%nat -> Z.of_nat (rk (a - 2)) = 256 * Z.of_nat (rk (a - 4)) + 17 * c1Z)%Z.
Proof.
  intro Ha.
  assert (Hr : forall k, (k <= S m)%nat -> Reg k) by exact HReg.
  split; [apply res_chunk; [(clear - HG0 HP Ha Hdiv Hm M;lia) | apply Hr; (clear - Ha;lia)]|].
  split; [apply res_chunk; [(clear - HG0 HP Ha Hdiv Hm M;lia) | apply Hr; (clear - Ha;lia)]|].
  destruct (res_orbit a ltac:(lia) (Hr a ltac:(lia)) (Hr (S a) ltac:(lia))) as [Eo _].
  split; [exact Eo|].
  rewrite (res_qY a ltac:(clear - HG0 HP Ha Hdiv Hm M;lia) (Hr a ltac:(clear - Ha;lia)) (Hr (S a) ltac:(clear - Ha;lia))).
  pose proof (Qh_mono 0 a ltac:(lia)) as M1. pose proof (Qh_mono a m Ha) as M2.
  split; [lia|]. split; [lia|].
  split.
  { rewrite Z.mul_comm, Z.div_mul by lia. fold M. rewrite (Qh_mod a Hq0). exact HwinB. }
  assert (two : forall b, (2 <= b)%nat -> (b <= S m)%nat -> Z.of_nat (rk b) = (256 * Z.of_nat (rk (b - 2)) + 17 * c1Z)%Z).
  { intros b Hb Hbm.
    destruct (res_orbit (b - 2) ltac:(clear - HP Hb Hbm Hdiv Hm M;lia) (Hr (b - 2)%nat ltac:(clear - HP Hb Hbm M;lia)) (Hr (S (b - 2)) ltac:(clear - HP Hb Hbm Hdiv M;lia))) as [E1 _].
    destruct (res_orbit (b - 1) ltac:(clear - HG0 HP Hb Hbm Hdiv Hm M;lia) (Hr (b - 1)%nat ltac:(clear - HP Hb Hbm M;lia)) (Hr (S (b - 1)) ltac:(clear - HG0 HP Hb Hbm Hdiv M;lia))) as [E2 _].
    replace (S (b - 2)) with (b - 1)%nat in E1 by (clear - HP Hb Hdiv M;lia). replace (S (b - 1)) with b in E2 by lia. clear - E1 E2 HP Hdiv M;lia. }
  split.
  - intro H2. apply two; lia.
  - intro H4. replace (a - 4)%nat with (a - 2 - 2)%nat by (clear - H4 HP Hdiv M;lia). apply two; (clear - H4 HP Ha Hdiv M;lia).
Qed.
End Stack.
End Res.
Unset Default Proof Using.
End lin3e21_res.

Module lin3r13_train.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_cells lin3s8_chain lin3s8_absorb.
Local Open Scope N_scope.
Definition fsP (F : fam) : nat := match F with FO P _ | FE P _ | FVE P | FVO P => P end.
(* The arithmetic train traverses the same register in either mode.
   Absorption takes four zeroes from the leading run and leaves the rest intact. *)
Import lin3s11_tape.
Definition trainTape (absorb:bool) (p m:nat) (R:list run) :=
 if absorb then (S0,6 * LpN p - 4) :: (S1,6) :: regRuns (Nat.pred p) (Nat.pred m) ++ R
 else regRuns p m ++ R.
Definition trainValue (absorb:bool) F xm LP rho :=
 if absorb then vOf F xm LP rho - 1 else vOf F xm LP rho.
Definition trainInv (absorb:bool) F s f :=
 famOK F /\ (s <= maxSN F)%N /\ (if absorb then AInv F s f else CInv F s (Some f)).
Definition trainCfg l0 n F s R :=
 cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf).
End lin3r13_train.

Module lin3r14_train.
Import lin3r_rules lin3s11_tape lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain
 lin3s8_absorb lin3r13_tlaw lin3r13_train.
Local Open Scope N_scope.
Lemma fastStep8_k P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  3 * k1 + D2 + bD b = G + 2 + D.
Proof.
  intros HI Hf.
  pose proof HI as (w & Hokw & Hnw & Hlw & Hvw & Hsw & Hb).
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Hf) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  assert (EW : W = w ++ [b]).
  { destruct (okW_blk _ Hok) as [_ E1]. destruct (okW_blk _ Hokw) as [_ E2].
    rewrite length_app in E2. cbn [length] in E2. rewrite Nat.add_1_r, Hlw, Hvw in E2.
    rewrite HlW, HvW in E1. congruence. }
  subst W.
  pose proof (cellsW_nf w Hnw) as C1. pose proof (cellsW_nf W' HnW') as C2. rewrite EsD, HlW' in C2.
  rewrite cellsW_app in Hc. rewrite sD_app in Hsw.
  destruct Hb as [->| ->]; cbn [cellsW ccl sD dlt bD] in *; lia.
Qed.
Fixpoint gS2 (gs : list N) : N := match gs with [] => 0 | G :: gs' => G + 2 + gS2 gs' end.
Theorem fsRun_k gs : forall P rho D b k rho' D', InvB P rho D b -> fsRun P rho D b gs = Some (k, rho', D') ->
  3 * k + D' + bD b = gS2 gs + D + bD (lastB b gs).
Proof.
  induction gs as [|G gs IH]; intros P rho D b k rho' D' HI H; cbn [fsRun] in H.
  - injection H as <- <- <-. cbn. lia.
  - destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
    destruct (fsRun (S P) rho2 D2 pDp gs) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection H as <- <- <-.
    pose proof (fastStep8_k _ _ _ _ _ _ _ _ HI Ef) as E1.
    destruct (fastStep8_ok P true rho D b G 0 k1 rho2 D2 HI Ef) as [_ HI2].
    pose proof (IH _ _ _ _ _ _ _ HI2 Er) as E2. cbn [bD] in E2.
    replace (lastB b (G :: gs)) with (lastB pDp gs) by (destruct gs; reflexivity).
    cbn [gS2]. lia.
Qed.
Definition gS2C (p0 m : nat) : N := 2 * 4 ^ N.of_nat (p0 + 2 - m) * ((4 ^ N.of_nat m - 1) / 3).
Lemma gS2_reg m : forall p0, (m <= S p0)%nat -> 3 * gS2 (regGaps p0 m) + 2 * 4 ^ N.of_nat (p0 + 2 - m) =
  2 * 4 ^ N.of_nat (p0 + 2 - m) * 4 ^ N.of_nat m.
Proof.
  induction m as [|m IH]; intros p0 Hm; cbn [regGaps gS2].
  - cbn. lia.
  - destruct p0 as [|p0]; [assert (m = 0%nat) by lia; subst m; cbn; lia|].
    pose proof (IH p0 ltac:(lia)) as E. cbn [Nat.pred].
    pose proof (lin3e0_fastphi.LpN_q (S p0)) as EQ.
    replace (S p0 + 2 - S m)%nat with (p0 + 2 - m)%nat by lia.
    rewrite (pow4_S m). replace (p0 + 2 - m)%nat with (S (p0 + 1 - m)) in * by lia.
    rewrite (pow4_S (p0 + 1 - m)) in *.
    replace (4 ^ N.of_nat (S (S p0))) with (4 ^ N.of_nat (p0 + 1 - m) * 4 ^ N.of_nat (S m))
      in EQ by (rewrite <- N.pow_add_r; f_equal; lia).
    rewrite (pow4_S m) in EQ. nia.
Qed.
Lemma gS2C_eq p0 m : (m <= S p0)%nat -> gS2C p0 m = gS2 (regGaps p0 m).
Proof.
  intro Hm. pose proof (gS2_reg m p0 Hm) as E. unfold gS2C.
  destruct m as [|m]; [cbn [regGaps gS2]; cbn; lia|].
  pose proof (lin3e0_fastphi.LpN_q m) as EQ. rewrite <- EQ.
  replace (3 * LpN m + 1 - 1) with (LpN m * 3) by lia. rewrite N.div_mul by lia.
  rewrite <- EQ in E. nia.
Qed.
Lemma LpN_ge5 p : (1 <= p)%nat -> 5 <= LpN p.
Proof. intro H. destruct p as [|p]; [lia|]. cbn [LpN]. pose proof (LpN_pos p). lia. Qed.
Fixpoint famSn (m : nat) (F : fam) : fam := match m with O => F | S m' => famSn m' (famS F) end.
Definition isChainFam (F : fam) : bool := match F with FO _ tE | FE _ tE => true | _ => false end.
Lemma chO_reg F (f : fstate) (R : list run) LP xm rho D b p h1 R1 k1 rho2 D2 : f = (LP, xm, rho, D, b) ->
  R = (S0, 6 * LpN p) :: (S1, 6) :: (S0, h1) :: R1 -> isChainFam F = true ->
  fastStep8 (fsP F) rho D b (6 * LpN p) = Some (k1, rho2, D2) -> 9 <= h1 ->
  chO F (Some f) R =
  Some (3 * k1, famS F, vOf (famS F) xm (4 * LP + 1) rho2, (4 * LP + 1, xm, rho2, D2, pDp), pushn S0 h1 R1).
Proof.
  intros -> -> HF Hf Hh. destruct F as [P []|P []| |]; try discriminate; cbn [fsP] in Hf; cbn [chO chF];
    (replace ((6 =? 6) && (8 <? h1))%bool with true by (symmetry; apply andb_true_intro; split; [apply N.eqb_refl | apply N.ltb_lt; lia]));
    rewrite Hf; reflexivity.
Qed.
Definition isAbsFam (F : fam) : bool := match F with FO _ t1 | FE _ t1 => true | _ => false end.
Lemma absF_reg F (a : fstate) (R : list run) LP xm rho D p H1 R1 k1 rho2 D2 : a = (LP, xm, rho, D, pDp) ->
  R = (S0, 6 * LpN p - 4) :: (S1, 6) :: (S0, H1) :: R1 -> isAbsFam F = true -> (2 <= fsP F)%nat ->
  fastStep8 (fsP F) rho D pDp (6 * LpN p) = Some (k1, rho2, D2) -> 4 <= H1 ->
  absF F a R =
  Some (3 * k1, famS F, vOf (famS F) xm (4 * LP + 1) rho2 - 1, (4 * LP + 1, xm, rho2, D2, pDp), pushn S0 (H1 - 4) R1).
Proof.
  intros -> -> HF HP Hf Hh. pose proof (LpN_pos p).
  replace (6 * LpN p - 4 + 4) with (6 * LpN p) by lia.
  destruct F as [P []|P []| |]; try discriminate; cbn [fsP] in Hf, HP; unfold absF; cbn [famPT];
    (replace ((6 =? 6) && (4 <=? H1) && Nat.leb 2 P && isDp pDp)%bool with true
       by (symmetry; repeat (apply andb_true_intro; split); [apply N.eqb_refl | apply N.leb_le; lia | apply Nat.leb_le; lia | reflexivity]));
    replace (6 * LpN p - 4 + 4) with (6 * LpN p) by lia; rewrite Hf; reflexivity.
Qed.

Lemma train_one a p M R F s LP xm rho D b k rho' D' l0 n :
 trainInv a F s (LP,xm,rho,D,b) -> (a=false -> (1<=p)%nat) ->
 fastStep8 (fsP F) rho D b (6*LpN (S p)) = Some (k,rho',D') ->
 let LP' := 4*LP+1 in let s' := trainValue a (famS F) xm LP' rho' in
 trainInv a (famS F) s' (LP',xm,rho',D',pDp) /\
 trainCfg l0 n F s (trainTape a (S p) (S (S M)) R) -[tm]->*
 trainCfg l0 (N.to_nat (3*k)+n) (famS F) s' (trainTape a p (S M) R).
Proof.
 intros (_ & Hs & HI) Hp Ef. cbv zeta. set (T := (S1,6) :: regRuns (Nat.pred p) M ++ R).
 destruct a.
 - destruct HI as (P & HP & H2 & HL & Hv & -> & I).
   assert (G:isAbsFam F=true /\ (2<=fsP F)%nat) by (destruct (famPT_spec _ _ HP) as [->| ->];split;[reflexivity|exact H2|reflexivity|exact H2]).
   pose proof (LpN_pos p) as L.
   pose proof (absF_reg F _ _ LP xm rho D (S p) (6*LpN p) T k rho' D' eq_refl eq_refl (proj1 G) (proj2 G) Ef ltac:(lia)) as E.
   assert (H:AInv F s (LP,xm,rho,D,pDp)) by (exists P;repeat split;assumption).
   destruct (absF_sound F s _ _ _ _ _ _ _ l0 n Hs H E) as (A & B & C & E1).
   split;[exact (conj A (conj B C))|].
   (* Only the leading run of the remaining register is shortened. *)
   replace (pushn S0 (6*LpN p-4) T) with (trainTape true p (S M) R) in E1;[exact E1|].
   unfold T,trainTape. cbn [Nat.pred pushn]. destruct (6*LpN p-4) eqn:Z;[lia|reflexivity].
 - assert (G:isChainFam F=true) by (destruct HI as [(P & -> & _)|(P & -> & _)];reflexivity).
   pose proof (LpN_ge5 p (Hp eq_refl)) as L.
   pose proof (chO_reg F _ _ LP xm rho D b (S p) (6*LpN p) T k rho' D' eq_refl eq_refl G Ef ltac:(lia)) as E.
   destruct (chO_sound F s _ _ _ _ _ _ _ l0 n HI E) as (A & B & C & E1).
   split;[exact (conj A (conj B C))|].
   replace (pushn S0 (6*LpN p) T) with (trainTape false p (S M) R) in E1;[exact E1|].
   unfold T,trainTape. cbn [regRuns app pushn]. destruct (6*LpN p) eqn:Z;[lia|reflexivity].
Qed.
Theorem train_walk a m : forall p M R F s xm rho D b k rho' D' l0 n,
 trainInv a F s (LpN (fsP F),xm,rho,D,b) ->
 (1<=m<=p)%nat -> (m<M)%nat -> (a=false -> (m<p)%nat) ->
 fsRun (fsP F) rho D b (regGaps p m) = Some (k,rho',D') ->
 let F' := famSn m F in let LP' := LpN (fsP F + m) in
 let s' := trainValue a F' xm LP' rho' in
 trainInv a F' s' (LP',xm,rho',D',pDp) /\
 trainCfg l0 n F s (trainTape a p M R) -[tm]->*
 trainCfg l0 (N.to_nat (3*k)+n) F' s' (trainTape a (p-m) (M-m) R).
Proof.
 induction m as [|m IH];intros p M R F s xm rho D b k rho' D' l0 n I P L C H;[lia|].
 destruct p as [|p];[lia|]. destruct M as [|[|M]];[lia|lia|].
 cbn [regGaps fsRun Nat.pred] in H.
 destruct (fastStep8 (fsP F) rho D b (6*LpN (S p))) as [[[i r] d]|] eqn:E;[|discriminate].
 destruct (fsRun (S (fsP F)) r d pDp (regGaps p m)) as [[[j r'] d']|] eqn:T;[|discriminate].
 injection H as <- <- <-.
 destruct (train_one a p M R F s _ _ _ _ _ _ _ _ l0 n I ltac:(intros;lia) E) as (I' & W).
 cbv zeta. cbn [famSn Nat.sub]. destruct m as [|m].
 - cbn [regGaps fsRun] in T. injection T as <- <- <-.
   rewrite N.add_0_r, Nat.add_1_r, !Nat.sub_0_r, LpN_S. exact (conj I' W).
 - assert (HP:fsP (famS F) = S (fsP F)) by (destruct F;reflexivity).
   rewrite <-HP in T.
   assert (II:trainInv a (famS F) (trainValue a (famS F) xm (4*LpN (fsP F)+1) r)
                 (LpN (fsP (famS F)),xm,r,d,pDp)) by (rewrite HP,LpN_S;exact I').
   destruct (IH p (S M) R _ _ _ _ _ _ _ _ _ l0 (N.to_nat (3*i)+n)%nat II ltac:(lia) ltac:(lia) ltac:(intros;lia) T) as (J & W').
   replace (fsP F + S (S m))%nat with (fsP (famS F) + S m)%nat by lia.
   split;[exact J|]. eapply evstep_trans;[exact W|].
   replace (N.to_nat (3*(i+j))+n)%nat with (N.to_nat (3*j)+(N.to_nat (3*i)+n))%nat by lia. exact W'.
Qed.
End lin3r14_train.

Module lin3r14_mf.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_child lin3s8_chain lin3r13_tlaw lin3r13_train lin3r14_train.
Local Open Scope N_scope.
Definition regState (P : nat) (rho Dv : N) (b : ps) (p0 m : nat) : N * N :=
  let T' := Z.to_N (regT P rho Dv b p0 m) in
  let Dv' := sD (wordT (P + m) T') in
  ((T' + Dv') / 3, Dv').
Lemma regState_ok P rho Dv b p0 m k rho' Dv' : InvB P rho Dv b -> (1 <= m)%nat -> (m <= S p0)%nat ->
  fsRun P rho Dv b (regGaps p0 m) = Some (k, rho', Dv') ->
  regState P rho Dv b p0 m = (rho', Dv') /\ 3 * k = gS2C p0 m + Dv - Dv' - bD b.
Proof.
  intros HI H1 H2 Hr.
  destruct (regTrain_formula _ _ _ _ _ _ _ _ _ HI H1 H2 Hr) as (E1 & _ & _ & _ & E5).
  destruct (fsRun_T _ _ _ _ _ _ _ _ HI Hr) as (_ & _ & Hle).
  pose proof (fsRun_k _ _ _ _ _ _ _ _ HI Hr) as Ek.
  replace (lastB b (regGaps p0 m)) with pDp in Ek by (destruct m; [lia|reflexivity]). cbn [bD] in Ek.
  rewrite <- gS2C_eq in Ek by exact H2.
  assert (ET : Z.to_N (regT P rho Dv b p0 m) = 3 * rho' - Dv') by (rewrite <- E1; apply N2Z.id).
  unfold regState. rewrite ET in *. rewrite E5. split; [|lia].
  f_equal. replace (3 * rho' - Dv' + Dv') with (rho' * 3) by lia. apply N.div_mul. lia.
Qed.
Lemma CInv_InvB F s LP xm rho Dv b : CInv F s (Some (LP, xm, rho, Dv, b)) ->
  isChainFam F = true /\ LP = LpN (fsP F) /\ InvB (fsP F) rho Dv b.
Proof.
  intros [(P & -> & HL & _ & HI)|(P & -> & HL & _ & HI)]; cbn; auto.
Qed.
Local Close Scope N_scope.
End lin3r14_mf.

Module lin3s11_train.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r13_tlaw lin3r14_win lin3r14_train lin3r14_mf.
Local Open Scope N_scope.
Definition SzN (p k : nat) : N := 2 * 4 ^ N.of_nat (S p) * ((16 ^ N.of_nat (S k) - 1) / 15).
Lemma SzN_eq p k : Z.of_N (SzN p k) = SzC p k.
Proof.
  unfold SzN, SzC, pw.
  rewrite !N2Z.inj_mul, N2Z.inj_div, N2Z.inj_sub, !N2Z.inj_pow by lia. rewrite !nat_N_Z. reflexivity.
Qed.
Lemma uz_sign T0 b p0 k : (0 <=? UzC (Z.of_N (T0 + bD b)) p0 k)%Z = (SzN (p0 - k) k <=? 4 ^ N.of_nat k * (T0 + bD b)).
Proof.
  unfold UzC. rewrite <- SzN_eq.
  replace (pw k * Z.of_N (T0 + bD b))%Z with (Z.of_N (4 ^ N.of_nat k * (T0 + bD b))).
  2:{ unfold pw. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  destruct (N.leb_spec (SzN (p0 - k) k) (4 ^ N.of_nat k * (T0 + bD b))) as [H|H].
  - apply Z.leb_le. lia.
  - apply Z.leb_gt. lia.
Qed.
Definition tSubN (p0 m : nat) : N := 2 * 4 ^ N.of_nat (p0 + 3 - m) * ((16 ^ N.of_nat m - 1) / 15).
Lemma tSubN_eq p0 m : Z.of_N (tSubN p0 m) = tSubC p0 m.
Proof.
  unfold tSubN, tSubC.
  rewrite !N2Z.inj_mul, N2Z.inj_div, N2Z.inj_sub, !N2Z.inj_pow by lia. rewrite !nat_N_Z. reflexivity.
Qed.
Definition regTN (P : nat) (rho D : N) (b : ps) (p0 m : nat) : N := 4 ^ N.of_nat m * (3 * rho - D + bD b) - tSubN p0 m.
Lemma Z2N_sub a b : Z.to_N (Z.of_N a - Z.of_N b) = a - b.
Proof.
  destruct (N.le_ge_cases b a) as [H|H].
  - rewrite <- N2Z.inj_sub by exact H. apply N2Z.id.
  - replace (a - b) with 0 by lia. destruct (Z.of_N a - Z.of_N b)%Z eqn:E; try reflexivity. lia.
Qed.
Lemma regTN_eq P rho D b p0 m : regTN P rho D b p0 m = Z.to_N (regT P rho D b p0 m).
Proof.
  unfold regTN, regT. rewrite <- tSubN_eq.
  replace (4 ^ Z.of_nat m * Z.of_N (3 * rho - D + bD b))%Z with (Z.of_N (4 ^ N.of_nat m * (3 * rho - D + bD b))).
  2:{ rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  symmetry. apply Z2N_sub.
Qed.
Lemma val4_digit ds : Forall (fun d => d < 4) ds -> forall j, (lin3e0_fastphi.val4 ds / 4 ^ N.of_nat j) mod 4 = nth j ds 0.
Proof.
  induction ds as [|d ds IH]; intros HF j.
  - cbn [lin3e0_fastphi.val4]. rewrite N.Div0.div_0_l. destruct j; reflexivity.
  - inversion HF as [|? ? Hd Hds]; subst. cbn [lin3e0_fastphi.val4]. destruct j as [|j].
    + cbn [nth]. change (4 ^ N.of_nat 0) with 1. rewrite N.div_1_r.
      replace (d + 4 * lin3e0_fastphi.val4 ds) with (d + lin3e0_fastphi.val4 ds * 4) by lia.
      rewrite N.Div0.mod_add. apply N.mod_small. exact Hd.
    + cbn [nth]. rewrite Nat2N.inj_succ, N.pow_succ_r', <- N.Div0.div_div.
      replace ((d + 4 * lin3e0_fastphi.val4 ds) / 4) with (lin3e0_fastphi.val4 ds).
      * apply IH, Hds.
      * replace (d + 4 * lin3e0_fastphi.val4 ds) with (d + lin3e0_fastphi.val4 ds * 4) by lia.
        rewrite N.div_add by lia. rewrite N.div_small by exact Hd. lia.
Qed.
Definition dlo (d : N) : N := dlt (pairOf d).
Fixpoint sumN0 (l : list N) (h : nat) : N := match h with O => 0 | S h' => dlo (nth h' l 0) + sumN0 l h' end.
Fixpoint sumLo (l : list N) (h : nat) (acc : N) {struct h} : N :=
  match h with
  | O => acc
  | S h' => match l with [] => acc + 3 * N.of_nat h | d :: l' => sumLo l' h' (acc + dlo d) end
  end.
Lemma sumN0_cons d l h : sumN0 (d :: l) (S h) = dlo d + sumN0 l h.
Proof. induction h as [|h IH]; [cbn [sumN0 nth]; lia|]. cbn [sumN0 nth] in *. rewrite IH. lia. Qed.
Lemma sumN0_nil h : sumN0 [] h = 3 * N.of_nat h.
Proof.
  induction h as [|h IH]; [reflexivity|]. cbn [sumN0]. rewrite IH.
  replace (nth h (@nil N) 0) with 0 by (destruct h; reflexivity).
  replace (dlo 0) with 3 by reflexivity. rewrite Nat2N.inj_succ. lia.
Qed.
Lemma sumLo_eq h : forall l acc, sumLo l h acc = acc + sumN0 l h.
Proof.
  induction h as [|h IH]; intros l acc; [cbn [sumLo sumN0]; lia|].
  destruct l as [|d l]; cbn [sumLo].
  - rewrite sumN0_nil. reflexivity.
  - rewrite IH, sumN0_cons. lia.
Qed.
Lemma sD_lowW x h : sD (lowW x h) = sumN0 (tl (lin3e0_fastphi.digN x)) h.
Proof.
  destruct (lin3e0_fastphi.digN_spec x) as [Hv HF].
  induction h as [|h IH]; [reflexivity|]. cbn [lowW sD sumN0]. rewrite IH. f_equal.
  unfold dlo. f_equal. rewrite <- Hv at 1. rewrite val4_digit by exact HF.
  destruct (lin3e0_fastphi.digN x); destruct h; reflexivity.
Qed.
Definition sDT (P : nat) (T : N) : N := sumLo (tl (lin3e0_fastphi.digN (T / 4))) (Nat.pred P) 0.
Theorem sDT_eq P T : sDT P T = sD (wordT P T).
Proof. unfold sDT, wordT. rewrite sumLo_eq, sD_app, sD_lowW. cbn [sD dlt]. lia. Qed.
Definition regStateF (P : nat) (rho Dv : N) (b : ps) (p0 m : nat) : N * N :=
  let T' := regTN P rho Dv b p0 m in
  let Dv' := sDT (P + m) T' in
  ((T' + Dv') / 3, Dv').
Theorem regStateF_eq P rho Dv b p0 m : regStateF P rho Dv b p0 m = regState P rho Dv b p0 m.
Proof. unfold regStateF, regState. rewrite regTN_eq, sDT_eq. reflexivity. Qed.
End lin3s11_train.

Module lin3e21_chk.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_phi lin3e16_res lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert lin3e21_pass lin3e21_res.
Local Open Scope N_scope.
Definition Vk (P : nat) (d G0 : N) (k : nat) : N := 4 * p4 (S P) - 8 - 2 * Yk P d G0 k.
Definition sdV (P : nat) (V : N) : N := lin3s11_train.sumLo (tl (digN V)) (S P) 0.
Fixpoint gkL (d g : N) (cnt : nat) : list N := match cnt with O => [] | S c => g :: gkL d (16 * g + d) c end.
Lemma gk_shift d g k : gk d (16 * g + d) k = 16 * gk d g k + d.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [gk]. rewrite IH. reflexivity. Qed.
Lemma gkL_nth d cnt : forall g k, (k < cnt)%nat -> nth k (gkL d g cnt) 0 = gk d g k.
Proof.
  induction cnt as [|c IH]; intros g k Hk; [lia|]. destruct k as [|k]; [reflexivity|].
  cbn [gkL nth]. rewrite IH by lia. apply gk_shift.
Qed.
Definition regG (P : nat) (C : N) (kc : Z) (g : N) : bool :=
  (Z.of_N (sdV P (4 * p4 (S P) - 8 - 2 * (C - g))) + 4 * Z.of_nat P + 12 =? kc)%Z.
Definition QhC (P : nat) (d : N) (cz : Z) (g : N) : Z := (29 * Z.of_N g + 2 * Z.of_N d + cz - 2 * 4 ^ Z.of_nat (S P))%Z.
Definition resB0 (P j k0 : nat) (d G0 : N) (n m : nat) : bool :=
  let cz := Cz P in let C := Z.to_N cz in let M := p4 (S j) in let Q0 := QhC P d cz G0 in
  Nat.leb 1 P && (0 <=? cz)%Z && (1 <=? G0) && ((15 * G0 + d) mod M =? 0) && (gk d G0 n <=? C)
  && (C - G0 <? 2 * p4 (S P)) && passB P j ((C - G0) mod M) && Nat.leb (S m) n
  && (0 <=? Q0)%Z && (2 * QhC P d cz (gk d G0 m) <=? 5 * 4 ^ Z.of_nat (S P))%Z
  && winB (S P) k0 j (Z.to_N Q0 mod M).
Definition regL (P : nat) (d G0 : N) (n : nat) (kc : Z) (cnt : nat) : bool :=
  let C := Cn P in let L := gkL d G0 cnt in forallb (fun k => regG P C kc (nth k L 0)) (seq 0 cnt).
Definition resB (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z) : bool :=
  resB0 P j k0 d G0 n m && regL P d G0 n kc (S (S m)).
Lemma resB0_parts P j k0 d G0 n m : resB0 P j k0 d G0 n m = true ->
  (1 <= P)%nat /\ (0 <= Cz P)%Z /\ 1 <= G0 /\ (15 * G0 + d) mod p4 (S j) = 0 /\ gk d G0 n <= Cn P /\
  Cn P - G0 < 2 * p4 (S P) /\ passB P j ((Cn P - G0) mod p4 (S j)) = true /\ (S m <= n)%nat /\
  (0 <= Qh P d G0 0)%Z /\ (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true.
Proof.
  intro H. unfold resB0 in H. cbv zeta in H. fold (Cn P) in H.
  repeat (apply andb_prop in H as [H ?]).
  match goal with
  | H1 : winB _ _ _ _ = true, H2 : (2 * _ <=? _)%Z = true, H3 : (0 <=? QhC _ _ _ _)%Z = true,
    H5 : Nat.leb (S m) n = true, H6 : passB _ _ _ = true, H7 : (_ <? _) = true, H8 : (gk d G0 n <=? _) = true,
    H9 : (_ mod _ =? 0) = true, H10 : (1 <=? G0) = true, H11 : (0 <=? Cz P)%Z = true |- _ =>
      rename H1 into A1, H2 into A2, H3 into A3, H5 into A5, H6 into A6, H7 into A7, H8 into A8,
             H9 into A9, H10 into A10, H11 into A11
  end.
  apply Nat.leb_le in H, A5. apply Z.leb_le in A2, A3, A11. apply N.leb_le in A8, A10. apply N.ltb_lt in A7.
  apply N.eqb_eq in A9.
  repeat split; assumption.
Qed.
Lemma regL_nth P d G0 n kc cnt : regL P d G0 n kc cnt = true ->
  forall k, (k < cnt)%nat -> (k <= n)%nat -> regG P (Cn P) kc (gk d G0 k) = true.
Proof.
  intros H k Hk Hn. unfold regL in H. cbv zeta in H. rewrite forallb_forall in H.
  specialize (H k ltac:(apply in_seq; lia)). rewrite gkL_nth in H by lia. exact H.
Qed.
Lemma deb_dsweep P : debB P = true ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, debc P).
Proof.
  intro H. destruct (debB_spec P H) as (Yd & Ed & EY).
  apply rts_eqb_eq in EY. rewrite lin3m3_child.VplN_eq in Ed. rewrite Ed, EY.
  rewrite lin3c1_cfast2.phiONW2_phiON, lin3e0_fastphi.LpF_eq, <- lin3d31_orbit.phiO_N.
  replace (N.to_nat (2 * LpN P - 2)) with (2 * Lp P - 2)%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
Section Chk.
Variables (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z).
Hypothesis HB : resB P j k0 d G0 n m kc = true.
Lemma resB_parts :
  (1 <= P)%nat /\ (0 <= Cz P)%Z /\ 1 <= G0 /\ (15 * G0 + d) mod p4 (S j) = 0 /\ gk d G0 n <= Cn P /\
  Cn P - G0 < 2 * p4 (S P) /\ passB P j ((Cn P - G0) mod p4 (S j)) = true /\ (S m <= n)%nat /\
  (forall k, (k <= S m)%nat -> regG P (Cn P) kc (gk d G0 k) = true) /\
  (0 <= Qh P d G0 0)%Z /\ (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true.
Proof.
  pose proof HB as H. unfold resB in H. apply andb_prop in H as [H0 HF].
  destruct (resB0_parts P j k0 d G0 n m H0) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  repeat (split; [assumption|]). split; [|repeat split; assumption].
  intros k Hk. exact (regL_nth P d G0 n kc (S (S m)) HF k ltac:(clear - Hk;lia) ltac:(clear - B1 B3 B4 B8 Hk;lia)).
Qed.
Lemma regB_Reg k : (k <= S m)%nat -> Reg P d G0 kc k.
Proof.
  intro Hk. destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & HF & _).
  specialize (HF k Hk). unfold regG in HF. apply Z.eqb_eq in HF. fold (Yk P d G0 k) in HF. fold (Vk P d G0 k) in HF.
  assert (Hkn : (k <= n)%nat) by (clear - HG0 HP Hdiv Hk Hm;lia).
  pose proof (Yk_mod P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hkn) as EM.
  assert (H4 : Yk P d G0 k mod 4 = 0) by (apply (passB_mod4 P j); rewrite EM; exact Hwin).
  pose proof (gk_le P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin 0 k ltac:(clear;lia)) as Hge. cbn [gk] in Hge.
  assert (HY : Yk P d G0 k < 2 * p4 (S P)) by (unfold Yk; clear - Hge Hlt; lia).
  assert (E : sD (Bk P d G0 k) = sdV P (Vk P d G0 k)).
  { unfold Bk, hk, wk. rewrite (chB_low P _ HP H4 HY). fold (Vk P d G0 k).
    unfold sdV. rewrite lin3s11_train.sumLo_eq, lin3s11_train.sD_lowW. apply N.add_0_l. }
  unfold Reg. rewrite E. exact HF.
Qed.
Theorem resB_loop c l0 R :
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P c (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P d G0 k, Wk P d G0 k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & _).
  exact (res_loop P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin c l0 R).
Qed.
Theorem resB_loop_deb l0 R : debB P = true ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P (debc P) (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P d G0 k, Wk P d G0 k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof. intro H. exact (resB_loop (debc P) l0 R (deb_dsweep P H)). Qed.
Theorem resB_e19 a : (a <= m)%nat ->
  lin3e16_turn.Chunk P (kpZ P kc) kc (Wk P d G0 a) (rk P d G0 a) (nk P d G0 a) /\
  lin3e16_turn.Chunk P (kpZ P kc) kc (Wk P d G0 (S a)) (rk P d G0 (S a)) (nk P d G0 (S a)) /\
  (Z.of_nat (rk P d G0 (S a)) = 16 * Z.of_nat (rk P d G0 a) + c1Z P d kc)%Z /\
  (0 <= lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a))%Z /\
  (lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a) <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a) / 2) mod 4 ^ N.of_nat (S j)) = true /\
  ((2 <= a)%nat -> Z.of_nat (rk P d G0 a) = 256 * Z.of_nat (rk P d G0 (a - 2)) + 17 * c1Z P d kc)%Z /\
  ((4 <= a)%nat -> Z.of_nat (rk P d G0 (a - 2)) = 256 * Z.of_nat (rk P d G0 (a - 4)) + 17 * c1Z P d kc)%Z.
Proof.
  destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _ & Hq0 & Hq5 & HwB).
  exact (res_e19 P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k0 m Hm regB_Reg Hq0 Hq5 HwB a).
Qed.
End Chk.
End lin3e21_chk.

Module lin3e26_step.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c4_gap lin3d40_hp lin3m2_ahalf lin3s3_ret lin3e8_arith lin3e9_unit
 lin3e9_inv lin3e9_ret lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e19_cycle lin3e20_asc
 lin3e20_zone.
Lemma usedF_le4 F s : famOK F -> s <= maxS F -> forall k, k <= s -> usedF F s k <= 4 * k.
Proof.
  intros HF Hs. induction k as [|k IH]; intro Hk; [rewrite usedF_0 by assumption; lia|].
  destruct (usedF_succ F s k HF Hs ltac:(lia)) as (cc & _ & E & Hc). specialize (IH ltac:(lia)). lia.
Qed.
Lemma Geo_snoc cr : forall rs x, Geo cr rs -> (rs <> [] -> (256 * vv cr x = 1021 * vv cr (last rs 0%Z))%Z) ->
  Geo cr (rs ++ [x]).
Proof.
  induction rs as [|r rs IH]; intros x HG Hl; [cbn; auto|].
  destruct rs as [|r2 rs].
  - cbn [app Geo]. split; [apply Hl; discriminate|auto].
  - change ((r :: r2 :: rs) ++ [x]) with (r :: ((r2 :: rs) ++ [x])).
    destruct HG as [H1 H2]. change ((r2 :: rs) ++ [x]) with (r2 :: (rs ++ [x])).
    split; [exact H1|]. change (r2 :: (rs ++ [x])) with ((r2 :: rs) ++ [x]). apply IH; [exact H2|].
    intros _. apply Hl. discriminate.
Qed.
Lemma F2_last {A} (R : A -> A -> Prop) d : forall l l', Forall2 R l l' -> l <> [] -> R (last l d) (last l' d).
Proof.
  induction 1 as [|a b l l' Hab HF IH]; intro Hne; [contradiction|].
  destruct HF as [|a2 b2 l l' H2 HF]; [exact Hab|].
  change (R (last (a2 :: l) d) (last (b2 :: l') d)). apply IH. discriminate.
Qed.
Lemma rev_hd_last {A} (d : A) : forall l, l <> [] -> exists tl, rev l = last l d :: tl.
Proof.
  intros l Hne. destruct (exists_last Hne) as (l0 & x & ->). rewrite rev_app_distr, last_last. cbn. eauto.
Qed.
Lemma nth_len_last {A} (d : A) : forall l x, nth (length l) (x :: l) d = last (x :: l) d.
Proof.
  induction l as [|y l IH]; intro x; [reflexivity|]. cbn [length]. change (nth (S (length l)) (x :: y :: l) d) with (nth (length l) (y :: l) d).
  rewrite IH. reflexivity.
Qed.
Lemma blk_eq (K : Z) (Ball : list N) X0 rs :
  map Z.of_N Ball = Z.of_N X0 :: map (fun r => (K + 6 - 3 * r)%Z) rs ->
  Ball = X0 :: map (fun r => Z.to_N (K + 6 - 3 * r)) rs.
Proof.
  intro H. apply (f_equal (map Z.to_N)) in H. rewrite map_map in H.
  rewrite (map_ext _ (fun x => x)) in H by (intro; apply N2Z.id). rewrite map_id in H.
  rewrite H. cbn [map]. rewrite N2Z.id, map_map. reflexivity.
Qed.
Lemma gaps_blk P rs : map (fun X => (X - 2)%N) (map (fun r => Z.to_N (KR P + 6 - 3 * r)) rs) = gapsOf P rs.
Proof. unfold gapsOf. rewrite map_map. apply map_ext. intro r. lia. Qed.
Definition reOf (cr rl : Z) : Z := ((1021 * vv cr rl - cr) / 255)%Z.
Lemma reOf_spec cr rl x : vv cr x = (1021 * vv cr rl)%Z -> x = reOf cr rl.
Proof.
  unfold reOf, vv. intro H. replace (1021 * (255 * rl + cr) - cr)%Z with (x * 255)%Z by lia.
  symmetry. apply Z.div_mul. lia.
Qed.
Section Step.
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
Definition St26 (lb : side) (X0 : N) (Xs : list N) (Gx : N) (oa ob : option N) (z2 : list lev) (Rt : list run)
  (cf : Q * tape) : Prop :=
  exists Bs2 a Rr, ge2 Bs2 /\ (2 <= a)%N /\ cf = Walk lb (Bs2 ++ rev (X0 :: Xs)) a Rr /\
    gapsR Bs2 ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) =
    [S0]^^(N.to_nat Gx) *> den (runsA P oa (runsB P ob (runsZ (Pnx P) z2 Rt))) 0inf.
Definition rzNext (rz : list Z) : list Z :=
  removelast (trR (KR P) (256 * hd 0%Z rz + cr) (map gz (gapsOf P rz))).
Lemma e26_front k0 j Wa rhoa na Wb rhob nb lb (rz : list Z) X0 Xs xm x0 Gx oa ob z2 Rt cf :
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = (16 * Z.of_nat rhoa + c1)%Z ->
  Z.of_nat rhoa = (256 * x0 + 17 * c1)%Z -> x0 = (256 * xm + 17 * c1)%Z ->
  (0 <= qY P0 c1 kp kc rhoa)%Z -> (qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat Pb)%Z ->
  winB Pb k0 j (Z.to_N (qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  St26 (resL (resL lb nb Wb) na Wa) X0 Xs Gx oa ob z2 Rt cf ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] -> TrG P h c cr rz ->
  (30 * hd 0%Z rz = R30 P0 c1 kp kc (debc P0) xm)%Z -> (30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0)%Z ->
  (4096 <= Gx)%N ->
  (1021 * vv cr (last rz 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let rz' := rzNext rz in
  let re := reOf cr (last rz 0%Z) in
  let s1 := exS P (Z.to_N re) in
  let n1 := exN P (Z.to_N re) in
  exists Ball X0',
    cf -[tm]->+ Arr lb Ball P s1 n1 (Gx - 4) (den (runsA P oa (runsB P ob (runsZ (Pnx P) z2 Rt))) 0inf) /\
    ge2 Ball /\ rev Ball = X0' :: map (fun r => Z.to_N (KR P + 6 - 3 * r)) rz' /\
    (2 <= X0')%N /\ (30 * (Z.of_N X0' - 6) = L30 P0 c1 kp kc (Z.of_nat rhoa))%Z /\
    TrG P h c cr rz' /\ TrG P h c cr (rz' ++ [re]) /\ length rz' = length rz /\
    (30 * hd 0%Z rz' = R30 P0 c1 kp kc (debc P0) x0)%Z /\
    (s1 <= 2 * LpN (S P))%N /\ (Z.of_N (6 + 3 * s1 + n1) = KR P + 6 - 3 * re)%Z /\
    (Z.of_N (bOf (S P) s1) = KR P - 4 * re)%Z /\ (0 <= re)%Z.
Proof.
  intros Ca Cb Erb Era Ex0 Hq0 Hq5 HWn (Bs2 & a & Rr & HB2 & Ha & -> & EG) HX0 EXs Hne HT E30 EL30 HGx Hcap rz' re s1 n1.
  pose proof HT as (Hres0 & Hrng0 & Hgeo0 & Hnn0).
  assert (Hlast : (0 <= vv cr (last rz 0%Z) /\ Z.of_N (RloN P) <= last rz 0%Z)%Z).
  { destruct (exists_last Hne) as (l0 & x & El). rewrite El, last_last. rewrite El in Hrng0, Hnn0.
    apply Forall_app in Hrng0 as [_ A], Hnn0 as [_ B]. apply Forall_inv in A, B. destruct A as [A _]. split; assumption. }
  destruct Hlast as [Hvl Hrl].
  assert (Hcap19 : (1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0%Z rz + cr) + cr)
                    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr))%Z).
  { destruct rz as [|rh rt]; [congruence|]. cbn [length pred hd].
    pose proof (geo_nth cr rt rh (length rt) Hgeo0 (le_n _)) as EN. rewrite nth_len_last in EN.
    revert Hcap Hvl EN. generalize (vv cr (last (rh :: rt) 0%Z)). unfold vv.
    assert (HB : (0 < 256 ^ Z.of_nat (length rt))%Z) by (apply Z.pow_pos_nonneg; lia).
    revert HB. generalize (256 ^ Z.of_nat (length rt))%Z (1021 ^ Z.of_nat (length rt))%Z (AP P). clear.
    intros B A ap HB vl Hcap Hvl EN.
    replace (A * (255 * (256 * rh + cr) + cr))%Z with (256 * (A * (255 * rh + cr)))%Z by ring.
    rewrite <- EN. replace (256 * (B * vl))%Z with (B * (256 * vl))%Z by ring.
    apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hlo : (Z.of_N (RloN P) <= cr + hd 0%Z rz)%Z).
  { destruct rz as [|rh rt]; [congruence|]. cbn [hd]. apply Forall_inv in Hrng0. destruct Hrng0 as [A _]. clear - A Hcr0. lia. }
  destruct (N.to_nat a) as [|[|k]] eqn:Ek; [clear - Ha Ek; lia|clear - Ha Ek; lia|].
  destruct (e19_cycle P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb k0 j Wa rhoa na Wb rhob nb lb [] (btoks Bs2)
              (repeat Tp (S k)) (den Rr 0inf) rz X0 Xs xm x0 (btoks_ge2 Bs2 HB2) eq_refl Ca Cb Erb Era Ex0 Hq0 Hq5 HWn
              HX0 EXs Hne HT E30 EL30 Hlo Hcap19) as (ct & sf & inc & HC & Hsf & X).
  cbv zeta in X. fold P in X.
  destruct X as (Er' & Hr'mod & Hhd & E30' & EL30' & X).
  set (gz0 := (Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE (S P0) tE) rhoa rhoa) - Z.of_nat (cOv (S P0)) - Z.of_nat (debc P0) - U16 P0)%Z) in *.
  set (r' := (gz0 - Z.of_N (bOf (S P) sf))%Z) in *.
  set (n0 := (N.to_nat inc + (3 + nb))%nat) in *.
  assert (Erz' : removelast (trR (KR P) r' (map gz (gapsOf P rz))) = rz') by (unfold rz', rzNext; rewrite Er'; reflexivity).
  rewrite Erz' in *.
  destruct (crossSt P sf (N.of_nat n0) (N.of_nat (Z.to_nat gz0)) (gapsOf P rz)) as [[[Bs s'] n'] Ge] eqn:ECS.
  destruct X as (Hs' & HT' & Hlen & HF2 & HBl & Hemod & Hev & Run).
  pose proof (lin3e12_ret.crossSt_ge P (gapsOf P rz) sf (N.of_nat n0) (N.of_nat (Z.to_nat gz0))) as HBge.
  rewrite ECS in HBge. cbn [fst] in HBge.
  destruct (rev_hd_last 0%Z rz Hne) as (tl & Erev). rewrite Erev in Hev.
  assert (Ere : (Z.of_N Ge - Z.of_N (bOf (S P) s') = re)%Z) by (apply reOf_spec; exact Hev).
  assert (Hre_lo : (Z.of_N (RloN P) <= re)%Z).
  { rewrite <- Ere. revert Hev Hvl Hrl. unfold vv. generalize (Z.of_N Ge - Z.of_N (bOf (S P) s'))%Z (last rz 0%Z). intros; (clear - Hev Hrl Hvl P gz0; lia). }
  assert (Hre_hi : (re <= AP P + 1)%Z).
  { rewrite <- Ere. revert Hev Hcap. unfold vv. generalize (Z.of_N Ge - Z.of_N (bOf (S P) s'))%Z (last rz 0%Z). intros; (clear - Hcap Hev P gz0; lia). }
  assert (Hre_rng : RangeZ P re) by (apply RangeZ_of; assumption).
  assert (Hre0 : (0 <= re)%Z) by (clear - Hre_lo; lia).
  assert (Hb : (bOf (S P) s' <= Ge)%N) by (clear - Ere Hre0; lia).
  assert (ErN : (Ge - bOf (S P) s')%N = Z.to_N re) by (clear - Ere Hre0 Hb; lia).
  assert (HLand : LandP P (Ge - bOf (S P) s')).
  { apply (Wok_land P h c); [exact HW| |]; rewrite ErN, Z2N.id by exact Hre0; [rewrite <- Ere; exact Hemod|exact Hre_rng]. }
  destruct (lin3e15_inst.e9_unit P HP s' n' Ge Gx (ls (ls lb []) (btoks Bs))
              (den (runsA P oa (runsB P ob (runsZ (Pnx P) z2 Rt))) 0inf) Hs' Hb HLand HGx) as (Hs1 & _ & HU & HbO & Run2).
  rewrite ErN in Hs1, HU, HbO, Run2. fold s1 n1 in Hs1, HU, HbO, Run2. rewrite Z2N.id in HU, HbO by exact Hre0.
  exists ((6 + 3 * s' + n')%N :: Bs), (6 + 3 * sf + N.of_nat n0)%N.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
  -
    unfold Walk. rewrite Ek, btoks_app.
    unfold lin3w_wipe.CHr in Run. rewrite rs_rep in Run. change (ls lb []) with lb in Run, Run2.
    eapply progress_evstep_trans; [exact Run|].
    rewrite walk_blocks by (try reflexivity; exact HB2).
    change (tl0 (repeat Tp (S k))) with (repeat Tp k). rewrite rs_rep.
    replace k with (N.to_nat (a - 2)) by (clear - Ek; lia). rewrite EG.
    unfold Arr. change (btoks ((6 + 3 * s' + n')%N :: Bs)) with ([2; N.to_nat (6 + 3 * s' + n')] ++ btoks Bs).
    rewrite ls_app3. replace (N.to_nat (6 + 3 * s' + n')) with (6 + 3 * N.to_nat s' + N.to_nat n') by (clear; lia).
    exact Run2.
  - constructor; [clear; lia|exact HBge].
  - apply (blk_eq (KR P)). cbn [rev]. rewrite map_app. cbn [map]. exact HBl.
  - clear. lia.
  - exact EL30'.
  - exact HT'.
  -
    destruct HT' as (T1 & T2 & T3 & T4).
    split; [|split; [|split]]; try (apply Forall_app; split; [assumption|constructor; [|constructor]]).
    + rewrite <- Ere. exact Hemod.
    + exact Hre_rng.
    + apply Geo_snoc; [exact T3|]. intros _.
      assert (Hne' : rz <> []) by exact Hne.
      pose proof (F2_last (fun a b => vv cr b = (256 * vv cr a)%Z) 0%Z rz rz' HF2 Hne') as EL. cbv beta in EL.
      rewrite EL. rewrite <- Ere at 1. rewrite Hev. ring.
    + cbv beta. rewrite <- Ere, Hev. clear - Hvl. lia.
  - exact Hlen.
  - rewrite Hhd. exact E30'.
  - exact Hs1.
  - rewrite (KR_KU P HP). clear - HU. lia.
  - exact HbO.
  - exact Hre0.
Qed.
Definition UK : Z := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z.
Definition B2 : Z := (KR P + Z.max 0 UK + 4200)%Z.
Definition Broom : Z := (B2 + 4 * Z.of_N (LpN (PEof P)))%Z.
Definition fB (r : Z) : N := Z.to_N (KR P + 6 - 3 * r).
Definition chunk6 : Type := (list ps * nat * nat * list ps * nat * nat)%type.
Fixpoint ResOK (k0 j : nat) (xm x0 : Z) (chs : list chunk6) : Prop :=
  match chs with
  | [] => True
  | (Wa, rhoa, na, Wb, rhob, nb) :: chs' =>
    Chunk P0 kp kc Wa rhoa na /\ Chunk P0 kp kc Wb rhob nb /\ Z.of_nat rhob = (16 * Z.of_nat rhoa + c1)%Z /\
    Z.of_nat rhoa = (256 * x0 + 17 * c1)%Z /\ x0 = (256 * xm + 17 * c1)%Z /\
    (0 <= qY P0 c1 kp kc rhoa)%Z /\ (qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat Pb)%Z /\
    winB Pb k0 j (Z.to_N (qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true /\
    ResOK k0 j x0 (Z.of_nat rhoa) chs'
  end.
Fixpoint resS26 (lb : side) (chs : list chunk6) : side :=
  match chs with
  | [] => lb
  | (Wa, rhoa, na, Wb, rhob, nb) :: chs' => resL (resL (resS26 lb chs') nb Wb) na Wa
  end.
End Step.
End lin3e26_step.

Module lin3e30_gen.
Import lin3e16_turn lin3e16_chk lin3e21_res lin3e21_chk lin3e26_step.
Section Res.
Variables (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z).
Hypothesis HB : resB P j k0 d G0 n m kc = true.
Definition chk6 (a : nat) : chunk6 :=
  (Wk P d G0 a, rk P d G0 a, nk P d G0 a, Wk P d G0 (S a), rk P d G0 (S a), nk P d G0 (S a)).
Fixpoint chks (a cnt : nat) : list chunk6 := match cnt with O => [] | S c => chk6 a :: chks (S (S a)) c end.
Lemma ResOK_res : forall cnt a, 4 <= a -> a + 2 * cnt <= m + 2 ->
  ResOK P (c1Z P d kc) (kpZ P kc) kc k0 j (Z.of_nat (rk P d G0 (a - 4))) (Z.of_nat (rk P d G0 (a - 2))) (chks a cnt).
Proof.
  induction cnt as [|cnt IH]; intros a Ha Hm; [exact I|].
  cbn [chks]. unfold chk6. cbn [ResOK].
  destruct (resB_e19 P j k0 d G0 n m kc HB a ltac:(lia)) as (Ca & Cb & Erb & Hq0 & Hq5 & HW & E2 & E4).
  split; [exact Ca|]. split; [exact Cb|]. split; [exact Erb|]. split; [exact (E2 ltac:(lia))|].
  split; [exact (E4 Ha)|]. split; [exact Hq0|]. split; [exact Hq5|]. split; [exact HW|].
  specialize (IH (S (S a)) ltac:(lia) ltac:(lia)).
  replace (S (S a) - 4) with (a - 2) in IH by lia. replace (S (S a) - 2) with a in IH by lia. exact IH.
Qed.
End Res.
Lemma U16_fast P0 : U16 P0 = U16c P0 4.
Proof. unfold U16. rewrite U16c_eq. reflexivity. Qed.
End lin3e30_gen.
