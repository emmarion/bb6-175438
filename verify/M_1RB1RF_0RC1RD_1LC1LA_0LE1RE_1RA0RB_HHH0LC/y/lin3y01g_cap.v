From Coq Require Import List ZArith.
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity, only parsing) : bool_scope.
Lemma lazy_and (a b:bool) : (if a then b else false)=true <-> a=true /\ b=true.
Proof. destruct a,b;split;intro H;try discriminate H;try (destruct H;discriminate);auto. Qed.
Fixpoint allZ {A} (f:A->bool) (l:list A) : bool := match l with nil => true | cons x l => if f x then allZ f l else false end.
