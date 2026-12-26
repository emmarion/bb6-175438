From L3 Require lin3e270_range lin3e41_tow lin3e42_fast lin3e550_first lin3e568_cut lin3e568_lead lin3e570_row lin3e573_land lin3e579_speed lin3e581_paid lin3e581_range lin3e582_route lin3e584_plan lin3e584_row lin3e585_hit lin3e585_origin lin3e588_local lin3e588_step lin3e591_child lin3e592_base lin3e592_gate lin3e597_cut lin3e616_small lin3e622_link lin3e630_seed lin3e642_fund lin3e642_pay.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e570_row lin3e573_land lin3e42_fast lin3e579_speed lin3e270_range lin3e581_range lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_local lin3e591_child lin3e582_route lin3e585_origin lin3e585_hit lin3e588_step lin3e622_link lin3e616_small.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt.
From L3 Require Import lin3e642_pay.
Local Open Scope nat_scope.
Local Opaque visits_left.
From L3 Require Import lin3e642_fund lin3e592_base lin3e592_gate lin3e582_route lin3e581_paid lin3e630_seed.
Local Open Scope nat_scope.
Lemma full_gate k u :
 let d:=profile k 1 in let r:=amount k 1 in
 7<=k -> (forall h,S u<=h<=u+3 -> rowFund d r h) ->
 lin3e581_paid.accepts (dP d) (hitAt d r u).
Proof.
 intros d r K W. destruct (first_three k K) as (L & B & C & _).
 destruct (le_dec (lock 1 u) k) as [T|T].
 - assert (J:60<=k) by (change (128*(u/2+1)<=k) in T;lia).
   destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
   assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x J X);lia).
   pose proof (ready_root k x y J X Z0) as D.
   pose proof (advance_ready k (altitude k 1+3) 0 21 3 D L (Nat.lt_0_succ 2)) as R.
   exact (one_child k x y 1 u J X Z0 ltac:(lia) R W (early_child k 1 u T)).
 - pose proof (row_hit d r u (regA_PL k 5 ltac:(lia)) C W) as Hit.
   set (i:=rowIndex 1). exists (childH k i),(childH k i),0.
   destruct (young_width k K) as [H J].
   assert (Z0:S (childH k i)<=speed (S i)*(S u-S u/2)+digits i).
   { change (S (childH k i)<=128*(S u-S u/2)+377).
     change (~128*(u/2+1)<=k) in T. unfold i,rowIndex,childH,span.
     pose proof (Nat.Div0.mul_div_le u 2). pose proof (Nat.Div0.mul_div_le (S u) 2). lia. }
   exact (precise_hit k i (rowClass 1) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
     H J (young_ok k K) (W (S u) ltac:(lia)) (W (S (S u)) ltac:(lia)) (proj1 Hit) B Z0).
Qed.
Theorem fifth_four k a u :
 k=a+7 -> u+4<=visits_left a ->
 fourFund (profile k 1) (amount k 1) u.
Proof.
 intros E U. pose proof (fifth_paid k a E) as F.
 set (d:=profile k 1) in *. set (r:=amount k 1) in *.
 split;[intros i I0;exact (F i ltac:(lia))|].
 assert (W:forall h,S u<=h<=u+3 -> rowFund d r h) by (intros h T;exact (F h ltac:(lia))).
 pose proof (row_hit d r u (regA_PL k 5 ltac:(lia))
    (proj1 (proj2 (proj2 (first_three k ltac:(lia))))) W) as Q.
 exact (accepted_route (dP d) _ _ Q (full_gate k u ltac:(lia) W)).
Qed.
