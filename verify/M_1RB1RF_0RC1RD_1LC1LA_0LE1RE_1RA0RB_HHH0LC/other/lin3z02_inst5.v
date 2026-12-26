From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e52_even lin3e53_q3d lin3e57_e3 lin3e91_inst lin3e91_l5.
From L3 Require Import lin3b1_jump lin3d24_leftend lin3e17_val lin3e63_step lin3e72_ind lin3e60_k5 lin3e56_k5 lin3e53_e3.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e51_wakef lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_seq lin3e91_sweep lin3e91_irr lin3e91_chain lin3e96_ind lin3e121_ind lin3e96_inst lin3z02_cost lin3z02_gen.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem e3_IrrL' : IrrL 1 (lin3e53_e3.e3_mp0 - 2) (FarE lin3e53_e3.e3_P 3924 (N.to_nat lin3e53_e3.e3_g)).
Proof.
  pose proof (proj1 cost5) as H1. pose proof (proj1 (proj2 (proj2 cost5))) as H3. pose proof (proj2 (proj2 (proj2 cost5))) as H4.
  exact (IrrL_intro 1 _ _ 3924 _ (lp lv5) 5 _ (eq_sym lp2_lv5) eq_refl (eq_sym e3_Fb0) e3_cF le4_3924 lin3e91_l5.l5_size H3 H4 H1).
Qed.
Lemma Pb5 : (2 * lp lv5 + 5 + 3924)%nat = 11773%nat. Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.
Theorem inst5 : exists (s c : N) (U : list nat) (gd : nat), lin3e53_e3.e3_st = (FVE lin3e53_e3.e3_P, s, c) /\
  Z.of_nat gd = gDeath 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924) /\
  cfgR (ls (ls 0inf (map N.to_nat (pinchK 1) ++ lin3d24_leftend.KA)) (lin3e53_e3.e3_Kp ++ [O; N.to_nat lin3e53_e3.e3_np])) (N.to_nat c)
       (enc (fst (phiF (FVE lin3e53_e3.e3_P) (N.to_nat s)))) (tc (snd (phiF (FVE lin3e53_e3.e3_P) (N.to_nat s))) *> 0inf) -[tm]->+
  DthO 2 (Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924))) 1 (kOf (seqL 2) - 1) gd
       (fzB 11773 ([S1] *> [S0]^^(N.to_nat lin3e60_k5.g1r) *> lin3e52_even.fzV lin3e53_e3.e3_P 0inf)).
Proof.
  destruct (freeE_form _ _ _ _ _ _ _ _ _ _ lin3e91_inst.e3_fn) as (s & c & U & E & Em & (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9)).
  pose proof lin3e57_e3.e3_gap57 as Hg.
  assert (Ea : (lin3e53_e3.e3_mp0 - 2)%N = aE (N.to_nat lin3e53_e3.e3_sp) (N.to_nat lin3e53_e3.e3_np)) by (clear - Em; lia).
  destruct (inst_gen 1 _ _ _ _ 3924 _ _ U lin3e53_e3.e3_g (lp lv5) 5 lin3e53_q3d.q3_Fb lin3e60_k5.g1r 11773 (lin3e53_e3.e3_mp0 - 2)
     eq_refl (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 H9)))))))) Ea
     (eq_sym lp2_lv5) eq_refl (eq_sym e3_Fb0) (Nat.le_trans 2 4 3924 (proj1 (Nat.leb_le 2 4) eq_refl) le4_3924) e3_IrrL' (proj1 (proj2 cost5)) Pb5) as (gd & Eg & R).
  exists s, c, U, gd. split; [exact E|]. split; [exact Eg|exact R].
Qed.
