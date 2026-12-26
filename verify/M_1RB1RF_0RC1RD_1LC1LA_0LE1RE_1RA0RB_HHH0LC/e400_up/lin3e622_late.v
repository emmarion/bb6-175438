From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e570_row lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free lin3e588_step lin3e622_money lin3e622_early.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem late_more k x y :
 60<=k -> firstPrice k x -> thirdLimit k x y -> extendedLink k.
Proof.
 intros K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 set (J:=altitude k 1+3).
 assert (A:billFor k J 0 21) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (three_parent k ltac:(lia)))).
 pose proof (cert_part k x y J 0 21 K X Z0 D A (independent_tests k 21 0 (Nat.lt_0_succ 20))) as L.
 exact (covered_link k J 0 21 K ltac:(lia) D A (part_blocks k 0 21 ltac:(lia) L)).
Qed.
Theorem large_three k x y :
 60<=k -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 forall u,u<3 ->
 rowFund (profile k 1) (amount k 1) u.
Proof.
 intros K X Y Link.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 pose proof (advance_ready k (altitude k 1+3) 0 21 3 D Link (Nat.lt_0_succ 2)) as R.
 set (J:=altitude k 2+3).
 assert (A:billFor k J 1 3) by (split;[lia|];split;[apply le_n|apply three_child;lia]).
 pose proof (cert_part k x y J 1 3 K X Z0 R A (independent_tests k 21 1 (Nat.lt_0_succ 2))) as L.
 exact (part_funds k J 1 3 K (Nat.lt_0_succ _) R A L).
Qed.
