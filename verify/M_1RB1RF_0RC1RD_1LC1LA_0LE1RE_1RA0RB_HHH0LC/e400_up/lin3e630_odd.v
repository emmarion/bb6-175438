From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e570_slots lin3e41_tow lin3e525_tick lin3e557_fields lin3e570_quiet lin3e570_row lin3e583_lift lin3e20_zone lin3e42_fast lin3e558_quiet lin3e570_lift lin3e582_flow lin3e583_pass.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_offsets u :
 u mod 2=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E.
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S u)) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S u)) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S (S u))) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S (S (S u))) 2 ltac:(lia)). lia.
Qed.
Lemma odd_slots d r h G :
 h mod 2=1 ->
 slot3 d r h G=((h+3)/2,sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intro H. destruct (odd_offsets h H) as (A & B & C).
 unfold slot3. rewrite three_slots. replace (h+3) with (S (S (S h))) by lia.
 unfold feeAt,savedAt,rowPrice. rewrite <-A,<-B,<-C. reflexivity.
Qed.
Theorem odd_four_detail d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
   routeAt (dP d) (rowIn d r (h+3)) a p s b e w /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transfer d _ _ _ _ _ a p t b e v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Theorem odd_four d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) h 4 a p z b e w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (odd_four_detail _ _ _ _ _ _ _ _ _ _ _ R H F E V) as (w & s & A & B & T & L).
 exists w. split;[|exact L].
 apply (route_join _ _ h 3 1 _ _ _ a p s _ _ _ A).
 exists b,e,w. split;[exact B|]. repeat split;reflexivity.
Qed.
