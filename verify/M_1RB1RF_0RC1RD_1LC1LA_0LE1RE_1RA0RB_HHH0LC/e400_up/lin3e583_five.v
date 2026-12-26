From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e41_tow lin3e42_fast lin3e288_class lin3e537_cross lin3e521_scale lin3e558_quiet lin3e560_gap lin3e560_bank lin3e564_receipt lin3e570_row lin3e570_slots lin3e570_tune lin3e570_lift lin3e571_last lin3e572_start lin3e552_scan lin3e583_pass lin3e583_chain lin3e583_four.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition routeStart d r i n p v :=
 narrowSeed (dP d) v /\
 routeCovered (dP d) (rowIn d r) i n 0 false p (singleton (dP d) v).
Lemma observed_token d r p z w :
 RegA (dP d) -> spacing (dP d) p -> present d r 4 z -> LvD d ->
 observed (dP d) (rowIn d r 4) z w ->
 priceField (dvHeight (dP d) p) w -> tl w=[] ->
 exists y,strongPrice (dvHeight (dP d) p) y /\ emptySlots d r 5 (N.of_nat (y-2)) w [].
Proof.
 intros R S0 A D V (m & y & E & B) T.
 assert (F:2*dP d+7<=dvHeight (dP d) p).
 { pose proof (proj1 (proj1 (db_scale _ _ S0))).
   pose proof (proj1 (spacing_step _ _ S0)). lia. }
 assert (H:stocked (dP d) (dM d) w).
 { pose proof (fresh_stock (dP d) (dM d) y (dvHeight (dP d) p) R (max_width d D) F (proj1 B)) as M.
   unfold stocked. rewrite E. exact M. }
 pose proof (hold_row d r 4 z w (proj1 (proj2 D)) A V H) as P.
 exists y. split;[exact B|]. exact (conj P (conj (row_clock _ _ _ _ _ P (ex_intro _ m E)) T)).
Qed.
Theorem route_five d r i n p v :
 let P:=dP d in let e:=dvHeight P p in
 5<=P -> RegA P -> spacing P p -> loneAdmission d r -> initialBill d r ->
 5<=n -> e+3<=i -> routeStart d r i n p v ->
 exists w y,strongPrice e y /\ emptySlots d r 5 (N.of_nat (y-2)) w [] /\
   routeActions P (rowIn d r) 0 5 false p (singleton P v) false e w.
Proof.
 intros P e U R S0 B F L Cap [N C].
 destruct (row_contact d r p v R S0 B N) as (u & H & A & Q).
 destruct (route_first d r p u U R S0 F H Q) as (z & w & W & D & V & O1 & J & T).
 pose proof (row_join P (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W) as Z1.
 pose proof (route_include _ _ _ _ _ _ _ _ _ _ Z1) as Z0.
 pose proof (C 4 (dbHeight P p) z e w ltac:(lia) Cap Z0 V J) as Y.
 destruct (observed_token d r p z w R S0 D (proj1 (proj1 B)) O1 (price_single _ _ Y T) T) as (y & I0 & E).
 exists w,y. split;[exact I0|]. split;[exact E|].
 apply (route_join P (rowIn d r) 0 4 1 _ _ _ _ _ _ _ _ _ Z0).
 exists false,e,w. split;[exact V|]. repeat split;reflexivity.
Qed.
