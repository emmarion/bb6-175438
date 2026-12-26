From L3 Require lin3e227_upper lin3h12_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e297_threshold lin3e41_tow lin3e42_fast lin3e525_tick lin3e558_action lin3e570_row lin3e570_slots lin3e570_lift lin3e572_start lin3e583_lift lin3h50_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Open Scope nat_scope.
Lemma new_loose P p v :
 RegA P -> (4100<=v-lin3e227_upper.tollL (Pnx P))%Z -> actionAt (Pnx P) v false p [] false p (singleton (Pnx P) v).
Proof.
 intros R B. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply onward. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
Theorem birth_longD d r G w (a:bool) (p y:nat) :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routeGate d r 5 G -> (4100<=u-lin3e227_upper.tollL (Pnx P))%Z -> emptySlots d r 5 G w [] ->
 exists z,routeActionsD P (rowIn d r) 5 4 a p y w a p y z /\
   emptySlots d r 9 (keptAt d r 5) z (singleton (Pnx P) u).
Proof.
 intros P u R G0 N E.
 destruct (action_still _ _ _ _ _ _ _ _ (new_loose P p u R N) eq_refl) as (Ri & _).
 exact (route_fourD d r 5 G w a p y [] a p y _ R eq_refl G0 E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))).
Qed.
