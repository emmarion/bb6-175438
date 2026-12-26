From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e705_end lin3f02_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma two_left n : level n mod 4=2 -> Nat.even (S n)=false /\ leftCount (S n)=2.
Proof.
 intro H0. assert (H:(n+4) mod 4=2) by (replace (n+4) with (level n) by (unfold level;lia);exact H0).
 pose proof (Nat.div_mod_eq (n+4) 4) as D. rewrite H in D.
 set (d:=(n+4)/4) in *.
 assert (M:S n mod 4=3).
 { symmetry. apply (Nat.mod_unique _ 4 (d-1) 3);lia. }
 assert (Z:Nat.odd (S n)=true) by (apply Nat.odd_spec;exists (2*(d-1)+1);lia).
 split;[unfold Nat.odd in Z;destruct (Nat.even (S n));[discriminate|reflexivity]|].
 pose proof (left_one (S n)) as L. unfold leftCount in *.
 destruct (Nat.even (cntA (S n) false));[reflexivity|].
 destruct (proj1 L eq_refl) as [A|A];rewrite M in A;discriminate.
Qed.
