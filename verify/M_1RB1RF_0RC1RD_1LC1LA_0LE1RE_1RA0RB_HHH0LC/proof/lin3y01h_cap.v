From Coq Require Import List ZArith.
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity, only parsing) : bool_scope.
