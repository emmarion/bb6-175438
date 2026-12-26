From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e570_row lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free lin3e588_step lin3e616_late lin3e616_child.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem large_fund k x y :
 60<=k -> firstPrice k x -> thirdLimit k x y -> localLink k ->
 rowFund (profile k 1) (amount k 1) 0.
Proof.
 intros K X Y Link.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 pose proof (advance_ready k (altitude k 1+3) 0 13 1 D Link (Nat.lt_0_succ 0)) as R.
 set (J:=altitude k 2+3).
 assert (A:billFor k J 1 1) by (split;[lia|];split;[apply le_n|apply child_prices;lia]).
 pose proof (cert_part k x y J 1 1 K X Z0 R A (independent_tests k 13 1 (Nat.lt_0_succ 0))) as L.
 exact (part_funds k J 1 1 K (Nat.lt_0_succ _) R A L 0 (Nat.lt_0_succ _)).
Qed.
