From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e371_end lin3e213_train lin3e213_contact.
Import ListNotations.
From L3 Require Import lin3e359_return lin3e214_end lin3e240_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma debt_nonnegative q p d :
 scales4 q p -> (2*d<3*p4 q)%Z ->
 (0<=debtR (endHeight q p) (endValue q p d))%Z.
Proof.
 intros (P & Scale) D.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p d ltac:(lia) ltac:(unfold value;lia)) as U.
 pose proof (four_pos (p+q)). pose proof (four_pos (S (endHeight q p))).
 unfold debtR,endValue,dvValue. lia.
Qed.
