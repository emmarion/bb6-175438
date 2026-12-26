From L3 Require lin3e261_birth lin3e41_tow lin3e570_row lin3e582_route lin3e584_plan lin3e584_row lin3e619_guard lin3e619_short lin3e622_scan lin3e687_link lin3e689_digits lin3e93_sweep.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan lin3e93_sweep lin3e619_guard lin3e619_short lin3e570_row lin3e582_route.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice lin3e570_ready.childClock profile amount lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e622_scan lin3e261_birth.
Local Open Scope nat_scope.
Local Transparent lin3e570_ready.childClock amount.
From L3 Require Import lin3e689_digits lin3e687_link lin3e93_sweep.
Local Open Scope nat_scope.
Theorem arm_at_depth k z u :
 let d:=profile k z in let r:=amount k z in let g:=rowIn d r in
 7<=k -> 1<=z -> z+6<=k -> seedRoom d u ->
 armed d u (g 0) (g 1) (g 2) (rowPrice d r 2) /\
 (4*initialHit d r<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros d r g K W L Seed.
 pose proof (ready_all k z (k-6-z) K W ltac:(lia)) as C.
 destruct (full_link k z (k-6-z) _ K W ltac:(lia) C (le_n _))
   as (_ & _ & _ & R & _ & _ & F0 & [F14 _] & _).
 assert (F:forall h,h<3 -> rowFund d r h).
 { intros [|h] H;[exact F0|apply F14;lia]. }
 pose proof (first_hit d r R (proj1 (proj1 C)) F) as Hit.
 split;[|exact (proj2 Hit)].
 destruct (scan_second d r F) as (A & B & Scan & Z0).
 refine (conj R (conj Seed (conj A (conj B (conj Scan (conj Z0 _)))))).
 apply (proj1 (pair_route d _ _ _ R A B)). apply accepted_route.
 - rewrite (pair_hit d _ _ _ R A B). exact Hit.
 - rewrite (pair_hit d _ _ _ R A B). exact (initial_accept k z K W L (proj1 Hit)).
Qed.
