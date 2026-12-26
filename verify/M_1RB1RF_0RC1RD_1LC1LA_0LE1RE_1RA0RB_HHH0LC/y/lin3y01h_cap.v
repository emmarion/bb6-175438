From Coq Require Import List ZArith.
Notation lineCap := 166 (only parsing).
Notation rowMin := 1400 (only parsing).
Notation rowMinZ := 1400%Z (only parsing).
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity, only parsing) : bool_scope.
Lemma lazy_and (a b:bool) : (if a then b else false)=true <-> a=true /\ b=true.
Proof. destruct a,b;split;intro H;try discriminate H;try (destruct H;discriminate);auto. Qed.
Fixpoint allZ {A} (f:A->bool) (l:list A) : bool := match l with nil => true | cons x l => if f x then allZ f l else false end.
Lemma all_ok {A} (f:A->bool) l : allZ f l=true -> forall x,List.In x l -> f x=true.
Proof.
 induction l as [|y l IH];intros H x X;[destruct X|]. cbn [allZ] in H. apply lazy_and in H. destruct H as (B & C). destruct X as [->|X];[exact B|exact (IH C x X)].
Qed.
