From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma slot_offsets u :
 u mod 4=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E. pose proof (Nat.div_mod u 4 ltac:(lia)).
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S u)) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S u)) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S (S u))) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S (S (S u))) 2 ltac:(lia)). lia.
Qed.
