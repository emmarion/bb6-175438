From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e583_depth lin3e568_cut lin3e550_first lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free lin3e588_step lin3e616_price.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition localLink k :=
 routeLink (altitude k 1+3) (rowAt k 0 13) (rowAt k 1 1).
Theorem late_link k x y :
 60<=k -> firstPrice k x -> thirdLimit k x y -> localLink k.
Proof.
 intros K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 set (J:=altitude k 1+3).
 assert (A:billFor k J 0 13) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (parent_prices k ltac:(lia)))).
 pose proof (cert_part k x y J 0 13 K X Z0 D A (independent_tests k 13 0 (Nat.lt_0_succ 12))) as L.
 exact (covered_link k J 0 13 K ltac:(lia) D A (part_blocks k 0 13 ltac:(lia) L)).
Qed.
