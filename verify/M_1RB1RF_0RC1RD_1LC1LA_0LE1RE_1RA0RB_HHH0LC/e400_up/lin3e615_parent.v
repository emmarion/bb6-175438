From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e566_stream lin3e570_block lin3e570_chain lin3e570_ready lin3e570_row lin3e582_flow lin3e583_block lin3e583_lift lin3e583_pass lin3e615_edit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_stream lin3e570_row lin3e570_ready lin3e570_block lin3e570_chain lin3e566_core lin3e582_flow lin3e583_pass lin3e583_lift lin3e583_block lin3e615_edit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4.
Lemma paid_parent d r h z t v :
 overRow d r h z t -> t<>[] -> overRow d r h (paidRows v z) (paidRows v t).
Proof.
 intros (((A & E) & B) & V & T) L.
 destruct A as (rs & G & a & b & s & -> & M).
 change (s=t) in T. subst s. rewrite paid_cons by exact L.
 split;[|exact (conj V eq_refl)].
 split;[|exact B]. split;[|exact E].
 exists rs,G,a,b,(paidRows v t). exact (conj eq_refl M).
Qed.
Lemma parent_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) true p t false e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 true p z true p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) true p s false e w /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (route_four_detail d r (localDate (S h)) (rowGap d r h) z true p t false e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & O).
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exists s,w. auto.
Qed.
