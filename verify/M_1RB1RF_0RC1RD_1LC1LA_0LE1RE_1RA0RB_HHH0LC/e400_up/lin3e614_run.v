From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e525_depth lin3e525_bridge lin3e525_relay lin3e540_touch lin3e582_flow lin3e583_pass.
Import ListNotations.
From L3 Require Import lin3e614_free.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque atDate upperP freeAt lin3e525_relay.roomAt.
Theorem run_flat n Fb R Q h a p z b w c :
 lin3e525_relay.roomAt n (Q+S h) ->
 routeActions (upperP (level n)) (atDate (level n)) Q (S h) a p z b p w ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (Q+S h) w dst.
Proof.
 intros L (d & i & t & V & B) H.
 assert (E:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
    pose proof (route_order _ _ _ _ _ _ _ _ V);lia). subst i.
 assert (Less:Q<=Q+S h) by (clear;lia).
 pose proof (earlier_room n Q _ Less L) as Room.
 pose proof (flat_action _ _ _ _ _ _ _ _ V eq_refl) as Step.
 destruct (free_single n Fb R Q z t c Room H Step) as (s & P & F).
 replace (Q+S h) with (S Q+h) in * by lia.
 destruct (free_actions n Fb R (S Q) h d p t b w s
    (earlier_room n _ (S Q+h) (Nat.le_sub_l _ _) L) B F) as (dst & U & A).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ P U) A).
Qed.
