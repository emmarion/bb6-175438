From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e224_cross lin3e227_relay lin3e230_cost lin3e230_fire lin3e230_tight lin3e232_upper lin3e255_tick lin3e257_gate lin3e273_merge lin3e366_join lin3e370_initial lin3e371_drain lin3e371_end lin3e372_range lin3e38_fin lin3e391_range lin3e42_fast lin3e503_direct lin3e504_class lin3e504_hist lin3e505_pay lin3e505_step lin3e506_start lin3e508_dist lin3e512_range lin3e513_arrive lin3e513_gap lin3e513_seed lin3e525_pass lin3e525_tick lin3e526_stop lin3e526_test lin3e546_all lin3e546_gate lin3e550_scale lin3e557_band lin3e595_gate lin3e595_range lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e230_cost lin3e42_fast lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_cross lin3e227_relay lin3e230_fire lin3e230_tight lin3e255_tick lin3e504_hist lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place lin3e550_scale lin3e20_zone lin3e505_step lin3e526_stop lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token exitPay outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e525_pass lin3e503_direct lin3e504_hist lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e557_band lin3e595_gate lin3e504_class lin3e505_step lin3e525_pass lin3e546_all lin3e255_tick lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque due.
From L3 Require Import lin3e513_gap lin3e391_range lin3e232_upper lin3e230_fire lin3e508_dist lin3e224_cross lin3e370_initial lin3e371_drain lin3e371_end lin3e372_range lin3e221_loop lin3e366_join lin3e513_arrive lin3e506_start lin3e526_test lin3e513_seed lin3e512_range lin3e273_merge lin3e595_gate lin3e595_range lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lastPaid exitPay outR payout.
Local Opaque lin3e257_exit.exitR lin3e507_seq.fee thirdGap.
Lemma priced_limits n j :
 let ka:=level n in (6<=ka)%nat -> lin3e506_start.reserve ka j ->
 Z.of_nat j<=2*lin3e513_gap.saved ka 0 j /\ 2*lin3e513_gap.saved ka 0 j<p4 (third ka).
Proof.
 intros ka K [Y U].
 pose proof (wideD ka) as [W _].
 assert (D:(upperP ka+upperP ka+7<=throughD ka (depthD ka))%nat)
   by (unfold throughD,endHeight,qHigh;lia).
 pose proof (quad_le _ _ D) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (upperP ka)).
 assert (L:2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat j)
   by (rewrite quad_step in Y;nia).
 destruct (draw_band ka 0 0 K ltac:(lia) ltac:(lia)) as [D0 D1].
 destruct (draw_band ka 1 1 K ltac:(lia) ltac:(lia)) as [E0 E1].
 unfold lin3e513_gap.saved. rewrite lock_value.
 pose proof (lower_at _ _ _ _ (regA_PL ka 1 ltac:(lia)) L D0 E1) as B.
 pose proof (frozen_upper ka j _ _ ltac:(lia) D1 E0) as C. cbv zeta in C.
 pose proof (scale_sep n _ (regular_scale n)) as A. cbv zeta in A. fold ka in A.
 split;[exact B|].
 change (2*thirdGap (upperP ka) (frozen (upperP ka) j (exitPay ka 0 0) (exitPay ka 1 1))<p4 (third ka)).
 clear - A C U. lia.
Qed.
Local Open Scope nat_scope.
Definition firstD ka := root ka (paymentWidth ka 0) (paymentWidth ka 0) 3.
Lemma priced_stop n j :
 let ka:=level n in let row:=requestRow ka j in let d:=firstD ka in
 7<=ka -> lin3e506_start.reserve ka j -> fundsAt ka 3 (firstRow ka j) ->
 stops d [] row [] (balanceAt ka 44 9).
Proof.
 intros ka row d K R F. unfold row,requestRow. rewrite first_shape in F |- *.
 rewrite <-third_date. set (rs:=writes ka 3 2) in *.
 assert (U:5<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (K6:6<=ka) by lia.
 pose proof (safe_small ka 3 K6 ltac:(lia)) as S0.
 pose proof (proj1 (limit_iff _ _ K6) S0) as H.
 destruct (all_dates ka 3 2 0%N (Some 0%N) (Some 0%N) K6 H (conj eq_refl eq_refl)) as [Law Merge].
 change (merge_test (upperP ka) (D02K ka) (payout ka 0)) in Merge.
 destruct (regular_lands ka 0 K (at_four ka 0 K6 S0)) as ((L & V & W) & Tight).
 destruct (priced_limits n j K6 R) as [A B]. fold ka in A,B.
 pose proof (last_out ka 3 2 K6 ltac:(lia)) as E.
 fold rs in E.
 assert (E0:exitPay ka 3 2=payout ka 0) by reflexivity. rewrite E0 in E.
 assert (X:outR d (due ka 3) (length rs)=payout ka 0).
 { unfold rs,writes. rewrite length_map,length_seq. unfold payout,exitPay,outR. reflexivity. }
 cbn [stops frame]. fold rs.
 split.
 - split.
   + split.
     * exact (conj (root_ok ka (paymentWidth ka 0) (paymentWidth ka 0) 3 ltac:(lia))
         (conj (Nat.le_trans 4 5 _ ltac:(lia) U) (lower_tested (upperP ka) _ _ _ _ ltac:(lia) Law))).
     * change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka 3) rs) /\
          lastPaid (upperP ka) (due ka 3) rs=outR d (due ka 3) (length rs)).
       unfold lastPaid. rewrite E,X. auto.
   + split;[exact F|]. rewrite X. split.
     * split;[exact L|]. split;[exact V|]. unfold lin3e273_merge.gate. apply Bool.orb_true_iff. left. exact W.
     * change (0<=lin3e513_gap.saved ka 0 j)%Z. lia.
 - split;[exact U|]. exact (conj Tight B).
Qed.
