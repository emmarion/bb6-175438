From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e540_blocks lin3e540_touch lin3e558_action lin3e582_flow lin3e583_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma prefix_actions k Q q a p z b e w :
 schedule k Q q a p z b e w ->
 routeActions (upperP k) (atDate k) Q q a p z b e w.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z T;[exact T|].
 destruct T as (g & h & t & V & A).
 exists g,h,t. exact (conj (include_action _ _ _ _ _ _ _ _ (proj2 (act_visit _ _ _ _ _ _ _ _) V))
     (IH _ _ _ _ A)).
Qed.
