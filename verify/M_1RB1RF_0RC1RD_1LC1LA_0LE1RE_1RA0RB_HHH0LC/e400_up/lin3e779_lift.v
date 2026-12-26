From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_stream lin3e570_row lin3e570_ready lin3e570_block lin3e570_chain lin3e566_core lin3e582_flow lin3e583_lift lin3e572_depth lin3e583_block lin3e583_pass lin3e617_path.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) false p t true e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false p z false p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) false p s true e w /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (route_four_detail d r (localDate (S h)) (rowGap d r h) z false p t true e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & O).
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exists s,w. auto.
Qed.
Fixpoint parents (rows:nat->rowData) d : chain :=
 match d with
 | 0=>[]
 | S i=>parents rows i++[(desc (rows i),base (rows i))]
 end.
