From L3 Require lin3e228_loop lin3e255_tick lin3e257_measured lin3e27_geo lin3e283_age lin3e287_feed lin3e290_peak lin3e303_exact lin3e311_small lin3e312_test lin3e313_peel lin3e374_dates lin3e390_span lin3e41_tow lin3e420_clock lin3e432_window lin3e434_base lin3e434_bits.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_loop lin3e255_tick lin3e257_measured lin3e283_age lin3e287_feed lin3e290_peak lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e303_exact lin3e390_span lin3e27_geo lin3e312_test lin3e313_peel lin3e434_base lin3e434_bits lin3e420_clock lin3e432_window lin3e311_small.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque vL lin3e38_k2.kap2K local_price lin3e257_gate.outR remB.
Lemma due_from_test d z Q q r F :
 affine_feed (S q) d r F -> fits_at d (source z) Q r (S q) ->
 due_here d z (Q+q) (F q).
Proof.
 intros Feed Fit. specialize (Fit (Nat.lt_0_succ _)).
 rewrite Nat.sub_1_r in Fit. cbn [Nat.pred] in Fit.
 unfold due_here. rewrite (Feed q (Nat.lt_succ_diag_r _)). exact Fit.
Qed.
Lemma due_by_price ka d z Q q r F :
 LvD d -> numeric_row ka 0 d -> affine_feed (S q) d r F ->
 local_price ka 0 (source z) Q (vL (dlam d) (dkap d) r) (S q) ->
 due_here d z (Q+q) (F q).
Proof.
 intros H N A P.
 exact (due_from_test d z Q q r F A (proj2 (local_equiv ka 0 (source z) Q (S q) d r H N) P)).
Qed.
Lemma paid_root ka irr A Q z q j v :
 3<=ka -> 2<=A ->
 window ka (indexB irr A Q) (waitB irr A Q) (q+j) ->
 local_price ka 0 (source z) Q (vL (dlam (lowD ka v)) (dkap (lowD ka v)) (remB ka irr A Q)) (S q) ->
 due_here (lowD ka v) z (Q+q) (feedB ka irr A Q q).
Proof.
 intros K B W P.
 refine (due_by_price ka (lowD ka v) z Q q (remB ka irr A Q) (feedB ka irr A Q)
   (root_ok ka (ka+5) (ka+6) v K) (numeric_table ka v 0 0 0 0 0 0 0) _ P).
 apply (origin_feed ka irr A Q (S q) v j K B).
   rewrite Nat.sub_1_r. exact W.
Qed.
Local Transparent local_price remB.
Lemma zero_pass :
 local_price 6 0 (source fourMode) 592 W0 204.
Proof.
 intros _. destruct start_six as (P & R & _).
 exact (price_small 6 0 420 203 W0 8326 36 ltac:(clear;lia) P ltac:(clear;lia)
   (proj1 growth_bits) ltac:(clear;vm_compute;discriminate) R).
Qed.
Lemma six_input :
 vL (dlam (lowD 6 3)) (dkap (lowD 6 3)) (remB 6 false 24 592) = W0.
Proof. unfold W0,input_weight,remB. reflexivity. Qed.
Local Opaque remB W0.
Lemma due795 :
 due_here (lowD 6 3) fourMode 795 (remB 6 false 24 795).
Proof.
 pose proof (paid_root 6 false 24 592 fourMode 203 2 3 ltac:(lia) ltac:(lia)
    (proj2 (window_5124 205) ltac:(lia))) as F.
 unfold feedB in F. rewrite six_input in F. exact (F zero_pass).
Qed.
