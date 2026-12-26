From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e41_tow lin3e573_order lin3e570_row lin3e572_depth lin3e579_capital lin3e584_row lin3e584_plan lin3e584_test lin3e585_age lin3e555_order lin3e586_gain lin3e586_orbit lin3e587_edge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sectionCost a h :=
 let P:=sizeR a in let l:=scaleR a in let c:=offsetR a in let V:=totalR a in
 (vL l c (9*Z.of_nat P+111)<=V /\
 gainAt l (h-1) ((h-1)/2)*V<vL l c (ceiling P+1))%Z.
Definition rowAt k z h := rowDataOf (profile k z) (amount k z) h (altitude k z).
Definition linked k z := represents (accountAt k z) (rowAt k z 0).
Definition ready k z := initialCredit k z /\ startDigits k z /\ linked k z.
Definition billFor k I z h :=
 z<=k /\ altitude k (S z)+3<=I /\ sectionCost (accountAt k z) h.
Theorem cost_exact k z h :
 60<=k -> z<=k -> linked k z ->
 (sectionCost (accountAt k z) h <-> inRange (profile k z) (amount k z) (h-1)).
Proof.
 intros K Z0 (P & L & C & E).
 unfold sectionCost. rewrite P,L,C,E. cbv beta iota zeta delta [desc cash base rowAt].
 set (d:=profile k z) in *. set (r:=amount k z).
 pose proof (proj1 (profile_ok k z K Z0)) as D.
 pose proof (proj1 (proj2 D)) as H.
 unfold inRange. pose proof (profile_low k z) as A. fold d in A. rewrite A.
 rewrite (price_order _ (dkap d) _ r H),(price_strict _ (dkap d) (rowPrice d r (h-1)) _ H).
 rewrite <-(mass_mark d r (h-1) ((h-1)/2) D
   ltac:(pose proof (Nat.Div0.mul_div_le (h-1) 2);lia)). reflexivity.
Qed.
