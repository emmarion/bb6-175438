From L3 Require lin3h12_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e525_tick lin3e570_row lin3e570_slots lin3e570_lift lin3e572_start lin3e572_nine lin3e583_lift lin3h50_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Theorem route_birthD d r G w a p y :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routeGate d r 5 G -> narrowSeed (Pnx P) u -> emptySlots d r 5 G w [] ->
 exists z,routeActionsD P (rowIn d r) 5 4 a p y w a p y z /\
   emptySlots d r 9 (keptAt d r 5) z (singleton (Pnx P) u).
Proof.
 intros P u R G0 N E.
 destruct (action_still _ _ _ _ _ _ _ _ (new_single P p u R N) eq_refl) as (Ri & _).
 exact (route_fourD d r 5 G w a p y [] a p y _ R eq_refl G0 E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))).
Qed.
