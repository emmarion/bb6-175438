From L3 Require lin3e565_seed lin3e565_tail.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e565_seed lin3e565_tail.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_upper.tollL.
Local Open Scope nat_scope.
Lemma phase_cases y : 9<=y -> y mod 2=0 ->
 if Nat.eqb (y mod 4) 0 then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y)).
Proof.
 intros H E. pose proof (third_tail y H). unfold thirdDate in *.
 pose proof (Nat.div_mod y 2 ltac:(lia)).
 pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.mod_upper_bound y 4 ltac:(lia)).
 destruct (Nat.eqb (y mod 4) 0) eqn:A;[apply Nat.eqb_eq in A|apply Nat.eqb_neq in A];lia.
Qed.
