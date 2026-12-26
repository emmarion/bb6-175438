From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e240_count lin3e213_train lin3e116_abs lin3e214_end lin3e240_finish lin3e249_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train5_bounds q p I : scales5 q p -> within5 q I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=32*J /\ 2*J<=7*p4 (p+q).
Proof.
 intros H M J.
 destruct (wake5_guards _ _ _ H M) as (P & _ & _ & _ & _ & _ & L & U).
 destruct H as ((K & _) & D).
 pose proof (trv_formula p (wakeV q p I)) as E. fold (trainValue4 q p I) J in E.
 split;[unfold J,trainValue4;destruct p;[lia|apply bres_trv]|].
 rewrite p4plus.
 assert (G:4<=p4 p) by (pose proof (scale_square p K);nia).
 clear - G E D U L.
 revert E D U L G. generalize (wakeV q p I),(p4 p),(p4 q). intros x a b E D U L G.
 assert (A: a*(16*x)>=a*b) by (apply Z.le_ge;apply Z.mul_le_mono_nonneg_l;lia).
 assert (B: a*(3*x)<=a*(10*b)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C: a*(1024*a)<=a*b) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M: 4*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 ring_simplify in A. ring_simplify in B. ring_simplify in C. ring_simplify in E. lia.
Qed.
