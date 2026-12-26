From L3 Require lin3e259_index lin3e263_age lin3e311_bounds lin3e311_visits lin3e312_test.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index lin3e263_age.
Import ListNotations.
From L3 Require Import lin3e312_test lin3e311_bounds lin3e311_visits.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque weight1 weight2 lin3e302_test.fits_weight lin3e304_many.threshold lin3e39_inst.lamT.
Lemma middle_pass q : q<=12 ->
 local_price 5 1 (established 2 0 1) 36 weight1 q.
Proof.
 intros H Q. apply middle_early;[|lia].
 change (markerAt 2 (36+(q-1))<=24). unfold markerAt.
 assert (B:(36+(q-1)+1)/2<25) by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.
Lemma middle_miss : ~local_price 5 1 (established 2 0 1) 36 weight1 13.
Proof.
 intro H. apply middle_late. exact (H ltac:(clear;lia)).
Qed.
Lemma upper_pass q : q<=3 -> local_price 5 2 created 8 weight2 q.
Proof.
 intros H Q. apply top_early;[|lia].
 change ((8+(q-1)-1)/2<=4).
 assert (B:(8+(q-1)-1)/2<5) by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.
