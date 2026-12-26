From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e92_inv lin3e35_wok lin3e223_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exp_from_gates ka i t : gates ka i t -> largeExp ka i t.
Proof.
 intros [[_ [V _]] _]. unfold valOKh,hK in V. unfold largeExp.
 destruct (Nat.odd ka) eqn:E;[|lia].
 apply Nat.odd_spec in E. destruct E as [m E]. lia.
Qed.
