(* A frozen word with its last run cut open, and the blanks that a register uses there. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import frozen_word.
Import contact_child_words frozen_word.
Local Open Scope nat_scope.
Definition front t := 3*t+7.
Definition sizeV t := 7*t+17.
