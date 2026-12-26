From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e565_seed lin3e570_row lin3e570_lift lin3e570_ready lin3e570_chain lin3e582_flow lin3e583_pass lin3e583_block lin3e614_save lin3e614_free.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint duration (depth:nat) :=
 match depth with 0=>8 | S i=>4*duration i end.
Inductive canGrow (v:nat) : nat -> nat -> (nat->Z) -> nat -> list lev -> Prop :=
| atLeaf d r f z :
 RegA (dP d) -> dP f=Pnx (dP d) -> RegA (dP f) ->
 loneAdmission f (childClock d r 0) ->
 (forall i,i<=1 -> routePaid d r i) -> wideCredit (dP d) v ->
 emptySlots d r 5 (N.of_nat v) z [] ->
 canGrow v 0 (dP d) (rowIn d r) 5 z
| atParent dep d r h z t :
 RegA (dP d) ->
 (forall i,i<=h+duration dep -> routePaid d r i) ->
 overRow d r h z t ->
 canGrow v dep (Pnx (dP d)) (childClock d r) h t ->
 canGrow v (S dep) (dP d) (rowIn d r) (thirdDate h) z.
Lemma relabel P f h q a p z b w c e :
 routeActions P f h q a p z b p w -> routeActions P f h q c e z c e w.
Proof.
 revert h a z. induction q as [|q IH];intros h a z T.
 - destruct T as (_ & _ & ->). repeat split.
 - destruct T as (y & i & t & A & B).
   assert (J:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
     pose proof (route_order _ _ _ _ _ _ _ _ A);lia). subst i.
   exists c,e,t. split;[exact (ascendAt _ _ _ _ _ _ (flat_action _ _ _ _ _ _ _ _ A eq_refl))|].
   exact (IH _ _ _ B).
Qed.
