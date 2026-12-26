From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e371_end lin3e521_scale lin3e525_depth lin3e525_bridge lin3e525_relay lin3e540_touch lin3e540_visit lin3e577_tick lin3e578_move lin3e582_flow lin3e583_pass.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma actions_order P f q h a p z b e w :
 routeActions P f q h a p z b e w -> p<=e.
Proof.
 revert q a p z. induction h as [|h IH];intros q a p z T.
 - destruct T as (_ & -> & _). lia.
 - destruct T as (d & i & t & A & B).
   exact (Nat.le_trans _ _ _ (route_order _ _ _ _ _ _ _ _ A) (IH _ _ _ _ B)).
Qed.
Lemma flat_action P r a p z b i w :
 routeAt P r a p z b i w -> i=p -> goesUp P r z w.
Proof.
 intro V.
 destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|ds ss C x v p Scan Space].
 - intros _. exact A.
 - pose proof (short_grows j p). unfold e in *. lia.
 - unfold dbHeight,endHeight in *. lia.
Qed.
Local Opaque freeAt upperP.
Lemma free_single n Fb R Q z t c :
 lin3e525_relay.roomAt n Q -> freeAt n Fb R Q z c ->
 goesUp (upperP (level n)) (atDate (level n) Q) z t ->
 exists s,c -[tm]->+ s /\ freeAt n Fb R (S Q) t s.
Proof.
 unfold atDate. exact (lin3e578_move.free_up n Fb R Q z t c).
Qed.
Local Opaque atDate goesUp lin3e525_relay.roomAt.
Theorem free_actions n Fb R Q h a p z b w c :
 lin3e525_relay.roomAt n (Q+h-1) ->
 routeActions (upperP (level n)) (atDate (level n)) Q h a p z b p w ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAt n Fb R (Q+h) w dst.
Proof.
 revert Q a z c. induction h as [|h IH];intros Q a z c L T H.
 - destruct T as (_ & _ & ->). exists c. rewrite Nat.add_0_r. split;[constructor|exact H].
 - destruct T as (d & i & t & V & B).
   assert (E:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
      pose proof (route_order _ _ _ _ _ _ _ _ V);lia). subst i.
   assert (Less:Q<=Q+S h-1) by (clear;lia).
   pose proof (earlier_room n Q _ Less L) as Room.
   pose proof (flat_action _ _ _ _ _ _ _ _ V eq_refl) as Step.
   destruct (free_single n Fb R Q z t c Room H Step) as (s & P & F).
   replace (Q+S h) with (S Q+h) in * by lia.
   destruct (IH _ _ _ _ L B F) as (dst & U & A).
   exists dst. exact (conj (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ P U)) A).
Qed.
