From L3 Require lin3e20_zone lin3e223_place lin3e238_range lin3e27_geo lin3e302_pure lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e514_deficit lin3e522_exact lin3e554_factor lin3e93_sweep lin3ex6u_c_h18_call lin3ex6u_c_h20_adm lin3ex6u_c_h22_values lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e505_survive lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e546_order lin3h17_e549_bounds lin3h20_admt lin3h22_values lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e238_range lin3e554_factor lin3e40_l3 lin3e41_fin lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_survive lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3e522_exact lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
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
Lemma value_band_at ka U v c : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka (4*U+24) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt U -> lo3K ka<=v<=M3K ka.
Proof.
 intros K S0 H E [C0 C4]. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3ex6u_c_h20_adm.amount_band ka K S0 (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H)) as [Lo _].
 pose proof (lin3ex6u_c_h20_adm.amount_mass ka K S0 (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3ex6u_c_h20_adm.amount_exact ka K S0 (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)),MA in P0.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 pose proof lam3_ge as G. pose proof (wt_pos 0) as W0.
 revert E MA T P0. generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E MA T P0.
 assert (Y:0<=f*m).
 { replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0). }
 replace (f*(c*m)) with (c*(f*m)) in E by ring. replace (f*(wt 0*m)) with (wt 0*(f*m)) in MA by ring.
 replace (f*(wt U*m)) with (wt U*(f*m)) in T by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C0) as A0. pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C4) as A4.
 rewrite <-E in A0,A4. rewrite <-MA in A0. rewrite <-T in A4. unfold vL in A0,A4.
 split.
 - apply (Z.le_trans _ _ _ Lo). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
 - apply (fun X=>Z.le_trans _ _ _ X Hi). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
Qed.
Definition goodValue ka (U:nat) v := exists c,
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) /\
 wt 0<=c<=wt U /\ lin3x17_row.occurs c.
Theorem value_tests_at ka U v : (7<=ka<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) -> goodValue ka U v ->
 lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K S0 H Hd (c & E & C & Q).
 pose proof (value_band_at ka U v c ltac:(lia) S0 H E C) as Band.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma amount_good ka U u : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> (u<=U)%nat -> rootLimit ka (4*S (S u)+3) ->
 goodValue ka U (amountAt ka u).
Proof.
 intros K S0 HU L. exists (wt u). split;[exact (lin3ex6u_c_h22_values.amount_value ka u K S0 L)|].
 split;[split;apply wt_mono;lia|exact (lin3x17_row.occurs_wt u)].
Qed.
End Line.
