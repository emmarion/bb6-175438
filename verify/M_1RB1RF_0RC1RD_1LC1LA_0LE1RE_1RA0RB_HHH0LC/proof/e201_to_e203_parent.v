(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e51_vbf.
From L3 Require Import e17_to_e54_endl.
Unset Lia Cache. Unset Nia Cache.

Module lin3e201_law.
Import lin3e17_any lin3e51_blife.
Local Open Scope nat_scope.
Definition front t := 3*t+7.
End lin3e201_law.

Module lin3e203_parent.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeV t := 7*t+17.
End lin3e203_parent.
