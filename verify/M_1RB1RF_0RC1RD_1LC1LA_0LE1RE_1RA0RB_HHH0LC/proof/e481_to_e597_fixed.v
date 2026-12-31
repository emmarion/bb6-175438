(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e39_to_w48_pow.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3ex6_clear.
Import lin3e269_low lin3e269_middle lin3e269_high.
Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Definition wave ka B := (87+30*p4 ka)*B.
Definition fits (i t r:nat) (B:Z) : Prop :=
 (7<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ 1024*Z.of_nat r<=p4 t /\ 8192*powZ 10 i<=p4 t.
Lemma ten_pos i : 1<=powZ 10 i.
Proof. pose proof (powZ_pos 10 i ltac:(lia)). lia. Qed.
End lin3ex6_clear.
