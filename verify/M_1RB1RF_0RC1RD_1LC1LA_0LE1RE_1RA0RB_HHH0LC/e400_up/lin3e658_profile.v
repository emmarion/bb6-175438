From L3 Require lin3e316_wide lin3e584_row lin3e591_orbit lin3e592_base lin3e592_limit lin3e592_room lin3e593_mark lin3e593_merge lin3e644_row lin3e645_close lin3e646_variable lin3e648_mark lin3e648_wide lin3e658_correct lin3e658_general.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_row lin3e591_orbit lin3e644_row lin3e592_limit lin3e592_base.
Import ListNotations.
From L3 Require Import lin3e645_close lin3e646_variable lin3e593_mark lin3e593_merge lin3e592_room lin3e648_wide.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital.
From L3 Require Import lin3e648_mark lin3e316_wide.
Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e38_lvl.PL lin3e9_unit.AP lin3e15_cross.WokG lin3e9_inv.mZ.
From L3 Require Import lin3e658_general lin3e658_correct.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Theorem extend_profile k z r a A u :
 7<=k -> z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 extendible (profile k z) r u.
Proof.
 intros K Z0 H E. destruct (broad_profile k z K Z0) as (C & V & W).
 split;[exact C|]. split;[exact V|].
 intros j I B.
 destruct (le_dec (lock z u) k) as [L|L].
 2:{ pose proof (proj1 (profiles k z K Z0)) as D.
     exact (proj1 (proj2 (wide_properties _ D W)) _
       (late_scan k z r a u K Z0 (proj1 H) ltac:(lia) j I) B). }
 pose proof (base_room z u). assert (M:60<=k) by lia.
 destruct (Nat.eq_dec z 0) as [T|T].
 - subst z. rewrite (E eq_refl) in H.
   apply (broad_mark adjustment k 0 r a u j initial_coeff M Z0 H I B).
   exists (testWidth k 0 u). split;[exact (proj1 (test_room k 0 u L))|].
   split;[exact (fourth_wok k u j L I)|intro;exact (fourth_merge k u j L I)].
 - destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & F & U). subst A.
   exact (broad_mark f k z r a u j F M Z0 H I B
     (lin3e646_variable.early_marker f F k z u j ltac:(unfold rowIndex;lia) I L)).
Qed.
