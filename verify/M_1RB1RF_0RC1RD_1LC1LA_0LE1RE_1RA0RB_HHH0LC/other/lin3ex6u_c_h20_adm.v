From L3 Require lin3e15_inst lin3e20_zone lin3e223_place lin3e237_amount lin3e238_range lin3e257_measured lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e504_age lin3e508_dist lin3e514_deficit lin3e516_digit lin3e525_pass lin3e537_cross lin3e549_error lin3e549_fee lin3e549_field lin3e549_weight lin3e551_gap lin3e554_factor lin3e554_guard lin3e578_head lin3e93_sweep lin3e9_inv lin3ex6u_c_h18_call lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e505_survive lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e546_order lin3h17_e549_bounds lin3h20_admt lin3h22_values lin3k_phi lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e238_range lin3e554_factor lin3e516_digit lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e537_cross lin3e504_age lin3e508_dist lin3e257_measured lin3e20_zone lin3e9_inv lin3e237_amount lin3e514_deficit lin3e223_place lin3e525_pass lin3e34_tr lin3e302_pure lin3e27_geo lin3e15_inst lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_survive lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation refund_rich := (@lin3ex6u_c_h18_call.refund_rich LINE_).
Local Open Scope Z_scope.
Local Opaque lam3 kap3K budget3 aged.
Lemma amount_mass ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 11 ->
 vL lam3 (kap3K ka) (lin3h20_admt.firstAmount ka)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka 0).
Proof.
 intros K S0 L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:lin3h20_admt.firstAmount ka=toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka 0)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka 0))).
 { rewrite <-(lin3h20_admt.core0_next ka 0),<-(lin3h20_admt.refund_core ka 0 K6). exact (lin3h20_admt.amount_row ka 1 (refund ka 2) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka 0))).
 { rewrite <-(lin3h20_admt.refund_core ka 0 K6). apply (refund_rich ka 2 K S0).
   exact (prior_limit ka (2*2+3) 11 K6 ltac:(lia) L). }
 pose proof (lin3h20_admt.root_ready_cycle ka 0 _ K6 L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma amount_exact ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 11 ->
 lin3h20_admt.firstAmount ka=budget3 ka (lin3h20_admt.core0 ka 0).
Proof.
 intros K S0 L. pose proof (amount_mass ka K S0 L) as M.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka 0) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,<-M in T. pose proof lam3_ge as G. unfold vL in T.
 apply (Z.mul_reg_l _ _ (lam3-1));lia.
Qed.
Lemma amount_band ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 24 ->
 lo3K ka<=lin3h20_admt.firstAmount ka<=M3K ka.
Proof.
 intros K S0 H. assert (K6:(6<=ka)%nat) by lia.
 rewrite (amount_exact ka K S0 (prior_limit ka 11 24 K6 ltac:(lia) H)).
 exact (proj1 (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 H))).
Qed.
Lemma amount_digit ka : (7<=ka<=31)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 11 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 (p4 (ka+8) | 15*vL lam3 (kap3K ka) (lin3h20_admt.firstAmount ka)).
Proof.
 intros K S0 L [z Z0]. assert (K6:(6<=ka)%nat) by lia.
 rewrite (amount_mass ka ltac:(lia) S0 L),(lin3h20_admt.core_age ka K6),aged_mass.
 pose proof (due_mass ka 2 0 K6) as D. change (due ka (2+0)) with (due ka 2) in D. rewrite D.
 change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2. rewrite Z.pow_1_r.
 assert (L2:lam2^2=1086683238481*p4 16) by reflexivity.
 assert (Q1:p4 39=p4 (31-ka)*p4 (ka+8)) by (rewrite <-quad_plus;f_equal;lia).
 assert (Q2:p4 39=p4 16*p4 23) by (rewrite <-quad_plus;reflexivity).
 rewrite L2. revert Z0. generalize (vL lam2 (kap2K ka) (due ka 0)). intros m Z0.
 exists (factor (upperP ka) lam2*muL lam2*1086683238481*p4 (31-ka)*z).
 transitivity (factor (upperP ka) lam2*muL lam2*1086683238481*z*p4 39).
 - rewrite Q2.
   replace (15*(factor (upperP ka) lam2*(muL lam2*(1086683238481*p4 16*m))))
     with (factor (upperP ka) lam2*muL lam2*1086683238481*p4 16*(15*m)) by ring.
   rewrite Z0. ring.
 - rewrite Q1. ring.
Qed.
Lemma amount_class ka : (7<=ka<=31)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 11 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 lin3h20_admt.firstAmount ka mod mZ (ka+7)=c3h ka.
Proof.
 intros K S0 L Hd. unfold c3h,c3K.
 apply (proj2 (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime)).
 unfold mZ. rewrite <-p4_eq. replace (S (ka+7)) with (ka+8)%nat by lia.
 exact (amount_digit ka K S0 L Hd).
Qed.
Theorem amount_adm ka : (7<=ka<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 24 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 loneAdmission (d3K ka 0 0 0) (lin3h20_admt.firstAmount ka).
Proof.
 intros K S0 H Hd. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_band ka ltac:(lia) S0 H) as Band.
 pose proof (amount_mass ka ltac:(lia) S0 (prior_limit ka 11 24 K6 ltac:(lia) H)) as Mv. rewrite (lin3h22_values.core_mass ka 0 K6) in Mv.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka (lin3h20_admt.firstAmount ka) _ K6 Mv (lin3x17_row.occurs_wt 0) Band) as [Land Merge].
 split;[|exact Merge].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 change (tested (ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka) (lin3h20_admt.firstAmount ka) []).
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split;[constructor|].
 change (newL (upstairs ka) (lin3h20_admt.firstAmount ka) []) with [lin3h20_admt.firstAmount ka].
 constructor;[exact (conj Band Land)|constructor].
Qed.
End Line.
