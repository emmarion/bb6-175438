From Coq Require Import Arith List Bool Lia.
From L3 Require Import lin3e498_short.
Local Open Scope nat_scope.
Definition extra ka :=
 if Nat.eqb ka 16 then 9 else
 if Nat.eqb ka 13 || Nat.eqb ka 20 || Nat.eqb ka 24 then 6 else 5.
Lemma extra_limits ka : 5<=extra ka<=9.
Proof. unfold extra. repeat destruct (_ =? _);simpl;lia. Qed.
Definition both_at ka h :=
 let '(a,b):=high_test ka 12 1 h in a && b.
Theorem short_cases ka : 6<=ka<45 ->
 high_test ka 12 1 (ka+extra ka)=(true,true).
Proof.
 intro K.
 assert (A:forallb (fun k=>both_at k (k+extra k)) (seq 6 39)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in A. specialize (A ka ltac:(apply in_seq;lia)).
 unfold both_at in A. destruct (high_test _ _ _ _) as [[] []];cbn in A;congruence.
Qed.
