From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e560_gap lin3e570_row lin3e570_slots lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e572_nine lin3e582_flow lin3e583_pass lin3e583_lift lin3e583_block lin3e583_four lin3e583_five lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma route_narrow d r p y :
 let P:=dP d in let e:=dvHeight P p in let G:=N.of_nat (y-2) in
 RegA P -> spacing P p -> p+6<=PEof P -> strongPrice e y ->
 routePaid d r 0 -> routeGate d r 5 G /\ narrowSeed (Pnx P) (sentAt d r 5 G).
Proof.
 intros P e G R S0 B Y [F L].
 destruct (spacing_step P p S0) as (I0 & _ & A).
 pose proof (proj1 (proj1 (db_scale _ _ S0))) as Z0.
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 assert (Q:(0<=hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5)) /\
   2*hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5))<=5*4^Z.of_nat (2*S P+2))%Z).
 { exact (conj (proj1 L) (proj1 (proj2 L))). }
 destruct (narrow_return P e y (rowPrice d r 5) (rowPrice d r 6)
    (rowPrice d r 8) (feeAt d r 5) R (A B) ltac:(unfold e;lia) Y X U W J (proj1 Q) (proj2 Q))
    as [M N].
 split;[|exact N]. split;[exact F|]. split;[exact L|].
 change (p4 (S (Pnx P))<=2*thirdGap (dP d) (savedAt d r 5 G))%Z in M.
 pose proof (four_pos (S (Pnx P))). lia.
Qed.
Theorem route_nine d r i n p v :
 let P:=dP d in let e:=dvHeight P p in
 RegA P -> spacing P p -> p+6<=PEof P -> loneAdmission d r ->
 initialBill d r -> routePaid d r 0 -> 9<=n -> e+3<=i -> routeStart d r i n p v ->
 exists z u,narrowSeed (Pnx P) u /\ overRow d r 0 z (singleton (Pnx P) u) /\
   routeActions P (rowIn d r) 0 9 false p (singleton P v) false e z.
Proof.
 intros P e R S0 H A F L B Cap T.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (route_five d r i n p v U R S0 A F ltac:(lia) Cap T) as (w & y & Y & E & W).
 destruct (route_narrow d r p y R S0 H Y L) as [G N].
 destruct (route_four d r 5 _ w false e [] false e _ R eq_refl G E (include_action _ _ _ _ _ _ _ _ (new_single P e _ R N)))
    as (z & V & D).
 exists z,(sentAt d r 5 (N.of_nat (y-2))). split;[exact N|]. split.
 - unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact D.
 - exact (route_join P (rowIn d r) 0 5 4 _ _ _ _ _ _ _ _ _ W V).
Qed.
