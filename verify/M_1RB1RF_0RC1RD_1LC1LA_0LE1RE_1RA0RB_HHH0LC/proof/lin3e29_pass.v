From L3 Require Import c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step e19_chain_to_chain
 s_collision_to_shed.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc
 lin3e15_psi lin3e19_land lin3e19_head.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem passE Pe (rho k1 : N) gc W s K l0 n c V Yr R : (k1 <= rho)%N -> (rho <= LpN Pe - 1)%N -> gc <= 3 ->
  enc (phiEN Pe (rho - k1)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  cfgR l0 n (enc (phiEN Pe rho))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FE Pe tE) rho k1) + gc) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R))
  -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE gc) s ++ K ++ [O; 3 + (3 * N.to_nat k1 + n)])) 2 Yr (tc tE *> R).
Proof.
  intros Hk Hr Hg HY HW Hd.
  destruct (phi_jump_N (FE Pe tE) rho k1 (usedFN (FE Pe tE) rho k1 + N.of_nat gc) l0 n
              (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk
              ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (usedFN (FE Pe tE) rho k1 + N.of_nat gc - usedFN (FE Pe tE) rho k1)%N with (N.of_nat gc)
    in Hj by lia.
  rewrite Nat2N.id, HY in Hj.
  replace (N.to_nat (usedFN (FE Pe tE) rho k1 + N.of_nat gc))
    with (N.to_nat (usedFN (FE Pe tE) rho k1) + gc) in Hj by lia.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Hj)|].
  pose proof (lin3c2_coll7 (keyE gc) l0 (3 * N.to_nat k1 + n) W s K _ tE _ tE c R HW Hd) as Hc.
  rewrite keyE_T, keyE_g in Hc by exact Hg. rewrite frozen_ls' in Hc. exact Hc.
Qed.
Local Open Scope N_scope.
Theorem psiE_G Pe wE : okG wE -> length wE = Pe ->
  psi (FE Pe tE) (idx wE) = (Ev wE - (4 * Z.of_nat Pe + 8))%Z.
Proof.
  intros Hok Hl. destruct (okG_blk wE Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FE Pe tE)) by (left; reflexivity).
  rewrite (psi_fam_G (FE Pe tE) (idx wE) HF) by (cbn [maxSN rrF isOdd levF]; lia).
  unfold offF. cbn [rrF hdF isOdd levF baseF tlen tc length]. rewrite Hb. lia.
Qed.
Theorem pass_numE Pe (rho g Y : N) l0 (n : nat) c V Yr R : (1 <= Pe)%nat -> rho <= LpN Pe - 1 -> 1 <= g ->
  (Z.of_N Y = psi (FE Pe tE) rho - Z.of_N g + (4 * Z.of_nat Pe + 8))%Z ->
  Y mod 4 = 0 -> Y < 4 ^ N.of_nat (S Pe) -> okW (lowW Y Pe) ->
  dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  let w := lowW Y Pe in
  valW w <= rho /\ exists s K', stk (dg w) = s :: K' /\
  cfgR l0 n (enc (phiEN Pe rho)) (tc tE *> [S0]^^(N.to_nat g) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; (3 + (3 * N.to_nat (rho - valW w) + n))%nat])) 2 Yr
       (tc tE *> R).
Proof.
  intros HP Hr Hg EY H4 Hlt Hok Hd w.
  pose proof (NF_lowW Y Pe) as Hn. fold w in Hn. pose proof (lowW_length Y Pe) as Hl. fold w in Hl.
  assert (ETv : Tv w = Y).
  { pose proof (Tv_lowW Y Pe) as E. fold w in E. rewrite H4, (N.mod_small _ _ Hlt) in E. lia. }
  assert (HS : ESt Pe w (valW w)).
  { unfold ESt. split; [exact Hok|]. split; [apply fzl_NF; exact Hn|]. split; [exact Hl|]. split; [exact HP|reflexivity]. }
  destruct (ESt_facts _ _ _ HS) as (Hs1 & Hphi & Hpsi). rewrite (nfrz_NF _ Hn), ETv in Hpsi.
  assert (Epsi : (psi (FE Pe tE) (valW w) = psi (FE Pe tE) rho - Z.of_N g)%Z) by lia.
  destruct (land (FE Pe tE) rho (valW w) g (or_introl eq_refl) ltac:(cbn [maxSN]; lia) ltac:(cbn [maxSN]; lia) Hg Epsi)
    as [Hle Hu].
  split; [exact Hle|].
  assert (HD : Forall (fun x => (x <= 1)%nat) (dg w)) by (apply dg_le1; exact Hn).
  destruct (stk (dg w)) as [|s K'] eqn:Est.
  { apply (f_equal (@length nat)) in Est. unfold stk in Est. rewrite length_rev, length_map in Est.
    destruct w as [|x w']; [cbn in Hl; lia|]. cbn [dg] in Est. rewrite length_app in Est.
    destruct x; cbn in Est; (clear - Est;lia). }
  exists s, K'. split; [reflexivity|].
  pose proof (passE Pe rho (rho - valW w) 0 (enc (dg w ++ [0%nat])) s (K' ++ [3%nat]) l0 n c V Yr R
                ltac:(lia) Hr ltac:(lia)) as H.
  replace (rho - (rho - valW w)) with (valW w) in H by (clear - HP Hle Hr Hs1 w;lia). rewrite Hphi, Hu, Nat.add_0_r in H.
  apply H; [reflexivity | | exact Hd].
  rewrite psweep_01 by (apply Forall_app; split; [exact HD | repeat constructor]).
  rewrite stk_snoc, Est. reflexivity.
Qed.
