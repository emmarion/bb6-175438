From L3 Require lin3e570_row lin3e573_land lin3e582_route lin3e584_row lin3e587_edge lin3e587_inside lin3e591_orbit lin3e592_base lin3e592_limit lin3e644_row lin3e645_close lin3e645_use lin3e646_variable lin3e647_price lin3e648_mark lin3e648_wide.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_row lin3e591_orbit lin3e570_row lin3e573_land lin3e587_inside lin3e644_row lin3e592_limit lin3e592_base.
Import ListNotations.
From L3 Require Import lin3e645_use lin3e645_close lin3e646_variable lin3e648_wide lin3e587_edge.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowFund rowPrice lin3e573_order.capital.
From L3 Require Import lin3e648_mark lin3e647_price lin3e582_route.
Local Open Scope nat_scope.
Local Transparent rowFacts.
Theorem profile_rules k z a r A h :
 7<=k -> z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 rowRules (profile k z) r h.
Proof.
 intros K Z0 H E. destruct (profiles k z K Z0) as (D & R & C).
 pose proof (proj1 H) as V.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V)))))) as Pos.
 split;[exact D|]. split;[exact Pos|]. split.
 - intros u U.
   assert (B:lin3e587_edge.inRange (profile k z) r u) by (split;[exact (proj2 (proj2 V))|exact U]).
   apply (fund_inside _ _ u u D R Pos B (le_n u)).
   destruct (le_dec (lock z u) k) as [L|L].
   + pose proof (fun j (J:j<=u/2)=>early_marks k z a r A u Z0 H E L j J
      (mark_in_range _ _ _ u j D Pos B (le_n u) J)) as All.
     split;[intros j J;exact (proj1 (All j J))|exact (proj2 (All _ (le_n _)) eq_refl)].
   + exact (aligned_inside _ _ _ _ D eq_refl R Pos B (le_n u) (late_scan k z r a u K Z0 V ltac:(lia))).
 - split.
   + intros j F. split;[exact F|]. set (u:=h+4*j) in *.
     assert (G:forall v,S u<=v<=u+3 -> rowFund (profile k z) r v) by
       (intros v Y;exact (F v ltac:(lia))).
     apply (accepted_route _ _ _ (row_hit _ _ u R Pos G)).
     destruct (le_dec (lock z u) k) as [L|L].
     * destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & T). subst A.
       pose proof (base_room z u).
       exact (lin3e645_use.one_child f B k r a z u ltac:(lia) Z0 H G
           (lin3e646_variable.early_child f B k z u L)).
     * exact (late_gate k z r a u K Z0 V ltac:(lia) G).
   + intros u _ j J B. destruct (le_dec (lock z u) k) as [L|L].
     * exact (proj1 (early_marks k z a r A u Z0 H E L j J B)).
     * destruct D as (_ & _ & _ & _ & Land & _).
       exact (Land _ (late_scan k z r a u K Z0 V ltac:(lia) j J) B).
Qed.
