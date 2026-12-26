From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh.
Import ListNotations.
From L3 Require Import lin3e243_affine lin3e243_range lin3e244_cap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition seed4 ka r h u rs y :=
 rs<>[] /\ series3 ka r h /\ aligned3 ka (shift3 ka u r) (freshL rs y) /\
 length rs<=u /\ (2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length rs))%Z.
