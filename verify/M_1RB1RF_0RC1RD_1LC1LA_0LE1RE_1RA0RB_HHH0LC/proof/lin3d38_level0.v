From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump lin3b2_sim.
Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3b1_jump lin3b2_rle lin3b2_sim lin3c7_ovf lin3d1_sim6 lin3d1_cycle lin3d1_level2
 lin3d24_leftend.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Definition NB : nat := N.to_nat 484302324.
Definition NW : nat := N.to_nat Wstar.
Definition gDn : nat := N.to_nat gD.
Definition Dw : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat VD.
Definition Barr0 (v : side) : Q * tape := denoteF (lm_out [] 156 XP t1 RR0B) v.
Lemma Bin_Barr0 r : Bin r = Barr0 ([0]^^NB *> r).
Proof. unfold Bin, Barr0, NB. reflexivity. Qed.
Lemma KA_snoc : KA = map N.to_nat (removelast KA_N) ++ [N.to_nat tB].
Proof.
  unfold KA. assert (E : KA_N = removelast KA_N ++ [tB]) by (vm_compute; reflexivity).
  rewrite E at 1. rewrite map_app. reflexivity.
Qed.
Lemma fw_app (A B : list nat) W : lin3w_episodes.fw (A ++ B) W = lin3w_episodes.fw B (lin3w_episodes.fw A W).
Proof. unfold lin3w_episodes.fw. rewrite fold_left_app. reflexivity. Qed.
Lemma startsPO'_fw A W : lin3w_wipe.startsPO' W = true -> lin3w_wipe.startsPO' (lin3w_episodes.fw A W) = true.
Proof.
  revert W. induction A as [|t A IH]; intros W HW; [exact HW|].
  change (lin3w_episodes.fw (t :: A) W) with (lin3w_episodes.fw A (wstep t W)). apply IH.
  unfold wstep. destruct (t - 2); reflexivity.
Qed.
Lemma Nle_nat (a b : N) : (a <= b)%N -> N.to_nat a <= N.to_nat b.
Proof. intro H. lia. Qed.
Lemma tB_ge : 221 <= N.to_nat tB.
Proof. change 221 with (N.to_nat 221). apply Nle_nat. unfold tB. lia. Qed.
Lemma tB_sub : N.to_nat (tB - 220) = S (N.to_nat tB - 221).
Proof. rewrite N2Nat.inj_sub. change (N.to_nat 220) with 220. pose proof tB_ge. lia. Qed.
Lemma NW_ge : 6 <= NW.
Proof. unfold NW. change 6 with (N.to_nat 6). apply Nle_nat. unfold Wstar. lia. Qed.
Lemma ret_eq W X :
  lin3w_wipe.cfgr 0inf 156 lin3w_episodes.XP ([1] *> [0]^^(N.to_nat tB - 221) *>
     rs (T1 :: tl0 (lin3w_episodes.fw (map N.to_nat (removelast KA_N)) W)) X) = Barr0 (rs (tl0 W) X).
Proof.
  cbn [rs]. rewrite (tl0_fw_trB (removelast KA_N) KA_rl_ge2).
  unfold Barr0. rewrite lm_out_denF. unfold RR0B. rewrite den_app. cbn [den]. unfold lin3w_wipe.cfgr, cfgR.
  rewrite tB_sub. generalize (N.to_nat tB - 221). intro m.
  generalize (den (trB (rev (removelast KA_N))) (rs (tl0 W) X)). intro Z.
  change (N.to_nat 156) with 156. change (N.to_nat 3) with 3. cbn [rs rc tc lpow Str_app app].
  rewrite lin3w_episodes.zeros_snoc'. reflexivity.
Qed.
Theorem leftend_ret_frame Atop W X : Forall (le 2) Atop -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr 0inf (Atop ++ KA) W X -[tm]->+ Barr0 (rs (tl0 (lin3w_episodes.fw Atop W)) X).
Proof.
  intros HA HW.
  assert (HK : Forall (le 2) (Atop ++ map N.to_nat (removelast KA_N)))
    by (apply Forall_app; split; [exact HA | apply Forall_le2_N, KA_rl_ge2]).
  pose proof (lin3w_episodes.stack_to_leftend_P (Atop ++ map N.to_nat (removelast KA_N)) (N.to_nat tB) W X HK HW tB_ge) as H.
  rewrite <- app_assoc, <- KA_snoc in H. eapply progress_evstep_trans; [exact H|].
  rewrite fw_app. rewrite ret_eq. apply evstep_refl.
Qed.
Theorem level0_AO r :
  Aarr ([0]^^(NW + 4) *> r) -[tm]->+ Barr0 ([0]^^NB *> [0]^^(gDn + 4) *> Dw *> r).
Proof.
  pose proof NW_ge as H6. replace (NW + 4) with (10 + (NW - 6)) by lia. rewrite (zeros_split 10 (NW - 6)).
  eapply progress_trans; [apply (proj1 leftend_A_half ([0]^^(NW - 6) *> r))|].
  unfold XAcfg, KA. rewrite <- (zeros_split 6 (NW - 6)). replace (6 + (NW - 6)) with NW by lia. unfold NW.
  rewrite <- XA_eq. eapply progress_evstep_trans; [apply phaseA|]. rewrite BarrD_eq. unfold Barr0, Dw, NB, gDn.
  apply evstep_refl.
Qed.
Lemma level0_B X : Barr0 ([0]^^NB *> X) -[tm]->+ Aarr X.
Proof. rewrite <- Bin_Barr0. unfold Bin, Aarr. exact (cycB_full X). Qed.
Local Open Scope nat_scope.
