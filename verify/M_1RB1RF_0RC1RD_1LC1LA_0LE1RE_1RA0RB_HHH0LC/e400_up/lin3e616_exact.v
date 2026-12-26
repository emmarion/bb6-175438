From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e588_cost lin3e41_tow lin3e570_row lin3e572_depth lin3e573_order lin3e579_capital lin3e584_plan lin3e584_row lin3e586_gain lin3e586_orbit lin3e587_edge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem exact_when_valid k z h :
 LvD (profile k z) -> linked k z ->
 (sectionCost (accountAt k z) h <-> inRange (profile k z) (amount k z) (h-1)).
Proof.
 intros D (P & L & C & E).
 unfold sectionCost. rewrite P,L,C,E. cbv beta iota zeta delta [desc cash base rowAt].
 set (d:=profile k z) in *. set (r:=amount k z).
 pose proof (proj1 (proj2 D)) as H.
 unfold inRange. pose proof (profile_low k z) as A. fold d in A. rewrite A.
 rewrite (price_order _ (dkap d) _ r H),(price_strict _ (dkap d) (rowPrice d r (h-1)) _ H).
 rewrite <-(mass_mark d r (h-1) ((h-1)/2) D
   ltac:(pose proof (Nat.Div0.mul_div_le (h-1) 2);lia)). reflexivity.
Qed.
