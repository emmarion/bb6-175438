From L3 Require lin3e15_ucls lin3e41_tow lin3e503_direct lin3e573_order lin3e584_row lin3e591_adjust lin3e591_orbit lin3e592_base lin3e592_gain lin3e592_limit lin3e592_room lin3e593_mark lin3e593_merge lin3e644_coeff lin3e644_row lin3e645_close lin3e645_use lin3e646_variable.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e573_order lin3e584_row lin3e591_orbit lin3e15_ucls lin3e503_direct lin3e644_row lin3e644_coeff lin3e592_limit lin3e592_base.
Import ListNotations.
From L3 Require Import lin3e645_use lin3e592_gain lin3e591_adjust lin3e645_close lin3e646_variable lin3e593_mark lin3e593_merge lin3e592_room.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
Lemma initial_coeff z : coeff z (adjustment z).
Proof.
 split;[split;[exact (proj1 (square_adjustment z))|apply Z.le_refl]|].
 exact (conj (adjustment_fifteen z) (start_div z)).
Qed.
Lemma early_marks k z a r A u :
 let d:=profile k z in
 z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 lock z u<=k ->
 forall j,j<=u/2 -> (dlo d<=valueAt d r u j<=dM d)%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r u j)) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) (valueAt d r u j)).
Proof.
 intros d Z0 H E L j I W. pose proof (base_room z u).
 assert (K:60<=k) by lia.
 destruct (Nat.eq_dec z 0) as [T|T].
 - subst z. rewrite (E eq_refl) in H.
   apply (lin3e645_use.one_mark adjustment initial_coeff k r a 0 u j K Z0 H I W).
   exists (testWidth k 0 u). split;[exact (proj1 (test_room k 0 u L))|].
   split;[exact (fourth_wok k u j L I)|intro;exact (fourth_merge k u j L I)].
 - destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & U). subst A.
   exact (lin3e645_use.one_mark f B k r a z u j K Z0 H I W
     (lin3e646_variable.early_marker f B k z u j ltac:(unfold rowIndex;lia) I L)).
Qed.
