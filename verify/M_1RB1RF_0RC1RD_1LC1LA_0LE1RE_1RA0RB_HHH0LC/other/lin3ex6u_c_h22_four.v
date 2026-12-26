From L3 Require lin3e20_zone lin3e27_geo lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e514_deficit lin3e522_exact lin3e525_tick lin3e554_guard lin3e93_sweep lin3ex6u_c_h18_call lin3ex6u_c_h22_general lin3ex6u_c_h22_values lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e505_survive lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e546_order lin3h17_e549_bounds lin3h22_four lin3h22_rises lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e20_zone lin3e514_deficit lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_survive lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3e522_exact lin3e525_tick lin3h22_values lin3h22_rises.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
From L3 Require Import lin3h22_four.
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
Lemma mixed_good ka U u : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> (S (S u)<=U)%nat -> rootLimit ka (4*S (S (S u))+3) ->
 lin3ex6u_c_h22_general.goodValue ka U (4*amountAt ka (S u)-3*amountAt ka u).
Proof.
 intros K S0 HU L. exists (4*wt (S u)-3*wt u). split;[exact (lin3ex6u_c_h22_values.mixed_value ka u K S0 L)|].
 split;[|exact (lin3x17_row.occurs_mixed u)].
 pose proof (wt_mono 0 (S u) ltac:(lia)). pose proof (wt_mono u (S u) ltac:(lia)).
 pose proof (wt_quad (S u)). pose proof (wt_mono (S (S u)) U ltac:(lia)). pose proof (wt_pos u). lia.
Qed.
Theorem fourth_tests ka : (7<=ka<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 48 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 let d:=d3K ka 0 0 0 in let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 budgeted d x4 [x3;4*x3-3*x2] /\
 lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2) /\
 merge_test (dP d) (dD0 d) (4*(4*x4-3*x3)-3*(4*x3-3*x2)).
Proof.
 intros K S0 H Hd d x2 x3 x4. assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (PL:forall Q, (Q<=48)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q 48 K6 HQ H)).
 assert (V:forall v, lin3ex6u_c_h22_general.goodValue ka 6 v -> lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
   merge_test (dP d) (dD0 d) v) by (intros v Gv;exact (lin3ex6u_c_h22_general.value_tests_at ka 6 v K S0 (PL (4*6+24)%nat ltac:(lia)) Hd Gv)).
 pose proof (lin3ex6u_c_h22_general.amount_good ka 6 3 K7 S0 ltac:(lia) (PL (4*S (S 3)+3)%nat ltac:(lia))) as A3.
 pose proof (lin3ex6u_c_h22_general.amount_good ka 6 4 K7 S0 ltac:(lia) (PL (4*S (S 4)+3)%nat ltac:(lia))) as A4.
 pose proof (mixed_good ka 6 2 K7 S0 ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as A23.
 pose proof (mixed_good ka 6 3 K7 S0 ltac:(lia) (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as A34.
 assert (A234:lin3ex6u_c_h22_general.goodValue ka 6 (4*(4*x4-3*x3)-3*(4*x3-3*x2))).
 { exists (4*(4*wt 4-3*wt 3)-3*(4*wt 3-3*wt 2)).
   pose proof (lin3ex6u_c_h22_values.mixed_value ka 3 K7 S0 (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as M34.
   pose proof (lin3ex6u_c_h22_values.mixed_value ka 2 K7 S0 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as M23.
   fold x2 x3 x4 in M34,M23. split;[unfold vL in *;lia|]. split.
   - pose proof (wt_quad 2). pose proof (wt_quad 3). pose proof (wt_quad 4). pose proof (wt_quad 5).
     pose proof (wt_mono 0 4 ltac:(lia)). pose proof (wt_pos 2). lia.
   - exists 4%nat,2%nat. split;[lia|]. rewrite (lin3h32_rows.cf_coef 4 2 ltac:(lia)). pose proof (lin3h30_ladder.wt_add 0 2) as W2e. pose proof (lin3h30_ladder.wt_add 0 3) as W3e. pose proof (lin3h30_ladder.wt_add 0 4) as W4e. cbn [Nat.add] in W2e,W3e,W4e. rewrite W2e,W3e,W4e. unfold lin3h32_line.cfL. change (Z.of_nat (4-2)) with 2. change (Z.of_nat 2) with 2. change (Z.of_nat 3) with 3. change (Z.of_nat 4) with 4. generalize (wt 0). generalize lam3. clear. intros l w. unfold muL. ring. }
 fold x2 x3 x4 in A3,A4,A23,A34.
 assert (E:lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2)).
 { unfold lastPaid. rewrite newL_two. reflexivity. }
 split;[|split;[exact E|exact (proj2 (proj2 (V _ A234)))]].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split.
 - constructor;[exact (proj1 (V _ A3))|]. constructor;[exact (proj1 (V _ A23))|constructor].
 - change (dP d) with (upstairs ka). rewrite newL_two.
   constructor;[destruct (V _ A4) as (X & Y & _);exact (conj X Y)|].
   constructor;[destruct (V _ A34) as (X & Y & _);exact (conj X Y)|].
   constructor;[destruct (V _ A234) as (X & Y & _);exact (conj X Y)|constructor].
Qed.
End Line.
