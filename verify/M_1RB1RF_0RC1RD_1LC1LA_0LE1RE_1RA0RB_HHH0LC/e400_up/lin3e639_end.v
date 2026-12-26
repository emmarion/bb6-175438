From L3 Require lin3e550_first lin3e617_path lin3e626_clock lin3e639_edge lin3e639_limit.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e550_first lin3e617_path lin3e626_clock.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e83_law.pK firstPrice clockAt lin3e637_depth.horizon.
From L3 Require Import lin3e639_limit lin3e639_edge.
Local Open Scope nat_scope.
Lemma seven_clock D x : length D=3 -> firstPrice 7 x ->
 clockAt D 10=829 /\ 10<=x-clockAt D 10<=13 /\ clockAt D 11=893 /\
 forall m, clockAt D m<=x <-> m<=10.
Proof.
 intros L X. pose proof (seven_limit x X) as B.
 assert (T:forall m,clockAt D m+3=64*(m+3)) by
    (intro m;rewrite caller_clock,L;reflexivity).
 pose proof (T 10). pose proof (T 11).
 split;[lia|]. split;[lia|]. split;[lia|]. intro m. pose proof (T m). lia.
Qed.
Definition atDepth D a m :=
 match a with 0=>clockAt D m | S b=>need D b m end.
Theorem last_funded_age D a m x :
 length D=3 -> firstPrice (a+7) x ->
 (atDepth D a m<=x <-> m<=10).
Proof.
 intros L X. destruct a as [|b].
 - exact (proj2 (proj2 (proj2 (seven_clock D x L X))) m).
 - replace (S b+7) with (b+8) in X by lia. exact (final_horizon D b m x L X).
Qed.
