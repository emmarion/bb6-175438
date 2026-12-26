From L3 Require lin3e15_inst lin3e20_zone lin3e223_place lin3e237_amount lin3e238_range lin3e257_measured lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e525_pass lin3e537_cross lin3e549_error lin3e549_fee lin3e549_field lin3e549_weight lin3e551_gap lin3e554_factor lin3e554_guard lin3e578_head lin3e93_sweep lin3h15_base lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h20_admt lin3h22_values lin3k_phi lin3x15_pay lin3x17_row lin3x34_c_h18_call.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e238_range lin3e554_factor lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e537_cross lin3e257_measured lin3e20_zone lin3e237_amount lin3e514_deficit lin3e223_place lin3e525_pass lin3e34_tr lin3e302_pure lin3e27_geo lin3e15_inst lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR.
From L3 Require Import lin3h20_admt.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation refund_rich := (@lin3x34_c_h18_call.refund_rich LINE_).
Local Open Scope Z_scope.
Local Opaque lam3 kap3K budget3 lin3e504_age.aged.
Lemma amount_mass ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 11 ->
 vL lam3 (kap3K ka) (firstAmount ka)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (core0 ka 0).
Proof.
 intros K S0 L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:firstAmount ka=toRow (lowD ka 3) (nextCore (lowD ka 3) (core0 ka 0)) (paidGap (lowD ka 3) (core0 ka 0))).
 { rewrite <-(core0_next ka 0),<-(refund_core ka 0 K6). exact (amount_row ka 1 (refund ka 2) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (core0 ka 0))).
 { rewrite <-(refund_core ka 0 K6). apply (refund_rich ka 2 K S0).
   exact (prior_limit ka (2*2+3) 11 K6 ltac:(lia) L). }
 pose proof (root_ready_cycle ka 0 _ K6 L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma amount_exact ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 11 ->
 firstAmount ka=budget3 ka (core0 ka 0).
Proof.
 intros K S0 L. pose proof (amount_mass ka K S0 L) as M.
 pose proof (triple_factor ka (core0 ka 0) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,<-M in T. pose proof lam3_ge as G. unfold vL in T.
 apply (Z.mul_reg_l _ _ (lam3-1));lia.
Qed.
Lemma amount_band ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 24 ->
 lo3K ka<=firstAmount ka<=M3K ka.
Proof.
 intros K S0 H. assert (K6:(6<=ka)%nat) by lia.
 rewrite (amount_exact ka K S0 (prior_limit ka 11 24 K6 ltac:(lia) H)).
 exact (proj1 (third_range ka _ ltac:(lia) (core_tiny ka K6 H))).
Qed.
Theorem amount_adm ka : (7<=ka<=166)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 24 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 loneAdmission (d3K ka 0 0 0) (firstAmount ka).
Proof.
 intros K S0 H Hd. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_band ka ltac:(lia) S0 H) as Band.
 pose proof (amount_mass ka ltac:(lia) S0 (prior_limit ka 11 24 K6 ltac:(lia) H)) as Mv. rewrite (lin3h22_values.core_mass ka 0 K6) in Mv.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka (firstAmount ka) _ K6 Mv (lin3x17_row.occurs_wt 0) Band) as [Land Merge].
 split;[|exact Merge].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 change (tested (ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka) (firstAmount ka) []).
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split;[constructor|].
 change (newL (upstairs ka) (firstAmount ka) []) with [firstAmount ka].
 constructor;[exact (conj Band Land)|constructor].
Qed.
End Line.
