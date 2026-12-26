From L3 Require lin3e233_train lin3e240_guard lin3e242_fall lin3e242_limit lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3h11_token lin3h12_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e537_cross lin3e520_gaps lin3e521_scale lin3e551_read lin3e558_quiet lin3e560_gap lin3e560_bank lin3e564_receipt lin3e564_small lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e537_drive lin3e233_mark lin3e281_clear lin3e582_route lin3e582_path lin3e552_scan lin3e583_lift lin3e583_block lin3e583_four lin3e93_sweep lin3h50_lift lin3h50_depth lin3h56_fact.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales4 := lin3e240_guard.scales4.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation tokT := lin3h11_token.tokT.
Local Notation gapT := lin3h11_token.gapT.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Local Notation restOf C x v p g :=
 (Z.to_nat (lin3e242_fall.rest4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) g)).
Lemma seed_short C v : narrowSeed C v -> lin3e306_gap.short_gap C v.
Proof. intros [A B]. split;[exact A|]. lia. Qed.
Lemma row_contactD d r i N p y v :
 let P:=dP d in let q:=PEof P in
 RegA P -> spacing P p -> loneAdmission d r -> narrowSeed P v -> 1<=N -> finalSize q p<=i ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 strongPrice (dbHeight P p) (creditOf P r v p) /\
 routeAtD P (rowIn d r 0) false (S p) y (singleton P v) true (finalSize q p) (restOf P r v p y)
   (fresh (creditOf P r v p)) /\
 present d r 1 (fresh (creditOf P r v p)).
Proof.
 intros P q R S0 A N0 HN Cap C.
 assert (Sc:scales4 q p) by (unfold spacing,lin3e240_guard.scales4,q in *;lia).
 pose proof (lin3e537_drive.final_drive d r v R A (seed_short _ _ N0)) as Dr.
 destruct (lone_range d r A) as (_ & X0 & X1).
 assert (Y:strongPrice (dbHeight P p) (creditOf P r v p)).
 { refine (proj2 (C 0 false (S p) y (singleton P v) ltac:(lia) _) eq_refl [] [] P r v p eq_refl eq_refl Dr Sc R X0 X1 Cap).
   repeat split;reflexivity. }
 split;[exact Y|]. split.
 - exact (lin3h12_route.frozenD P r [] [] P r v p y Dr Sc).
 - apply fresh_present.
   apply (fresh_stock (dP d) (dM d) _ (dbHeight P p) R (max_width d (proj1 (proj1 A))));[|exact (proj1 Y)].
   unfold dbHeight,lin3e371_end.endHeight,spacing,PEof,P in *. lia.
Qed.
Lemma route_choiceD d r rs x g gf p b :
 let P:=dP d in let j:=S (Pnx P) in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 let tok:=tokT [d] [s] r p in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z -> scales3 j p ->
 shortPath d [] s [] r /\
 routeAtD P r true (S (S p)) b [lvOf P s] false (3+z3 j p) (gapT [d] [s] r p b)
   [lvOf P (empty_row d r s (Z.to_N tok))] /\
 observed P r [lvOf P s] [lvOf P (empty_row d r s (Z.to_N tok))].
Proof.
 intros P j s tok U B <- F J R [A D] Sc.
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 split;[exact T|]. split.
 - exact (lin3h12_route.exitD P r d [] s [] p b eq_refl T Sc).
 - eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem route_fiveD d r i N p y v :
 let P:=dP d in let q:=PEof P in let j:=S (Pnx P) in
 let e1:=finalSize q p in let e2:=3+z3 j (p+q) in
 5<=P -> RegA P -> spacing P p -> loneAdmission d r -> initialBill d r ->
 5<=N -> e2<=i -> narrowSeed P v ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 exists w tok g,strongPrice (S (z3 j (p+q))) tok /\ emptySlots d r 5 (N.of_nat (tok-2)) w [] /\
   routeActionsD P (rowIn d r) 0 5 false (S p) y (singleton P v) false e2 g w.
Proof.
 intros P q j e1 e2 U R S0 A (F & L & B) HN Cap N0 C.
 assert (Cap1:e1<=i) by (unfold e1,e2,lin3e242_limit.finalSize,lin3e233_train.z3 in *;lia).
 destruct (row_contactD d r i N p y v R S0 A N0 ltac:(lia) Cap1 C) as (Y & T0 & Pr).
 set (cr:=creditOf P r v p) in *. set (g1:=restOf P r v p y) in *.
 destruct (row_three d r 1 (N.of_nat (cr-2)) (fresh cr) true e1
    (fun u V=>F u ltac:(lia)) Pr eq_refl) as (s & W & J & T & D).
 rewrite (row_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z9. rewrite T in Z9.
 assert (Z0:s=[lvOf P (rowList d r 4,sixGap P,Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (cr-2))))]) by exact Z9.
 clear Z9.
 assert (C1:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(lia))) as K.
 pose proof (low_contact P p cr (rowPrice d r 1) (rowPrice d r 2) R S0 Y
    ltac:(unfold P;lia) (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 assert (Sc:scales3 j (p+q)) by (unfold spacing,lin3e233_mark.scales3,j,q,PEof,Pnx in *;lia).
 destruct (route_choiceD d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (cr-2))) (p+q) g1 U Q (proj1 (price_position d r 4 M))
    C1 L B X Sc) as (SP & V & O1).
 assert (A3:routeActionsD P (rowIn d r) 0 4 false (S p) y (singleton P v) true e1 g1 s).
 { exists true,e1,g1,(fresh cr). split;[exact T0|].
   exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ g1 W)). }
 set (s0:=(rowList d r 4,sixGap P,Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (cr-2))))) in *.
 set (tok:=tokT [d] [s0] (rowIn d r 4) (p+q)) in *.
 assert (I0:strongPrice (S (z3 j (p+q))) (Z.to_nat tok)).
 { refine (proj1 (C 4 true e1 g1 s ltac:(lia) A3) eq_refl d [] s0 [] (p+q) Z0 eq_refl eq_refl SP Sc Cap). }
 set (w:=[lvOf P (empty_row d (rowIn d r 4) s0 (Z.to_N tok))]) in *.
 assert (V1:routeAtD P (rowIn d r 4) true e1 g1 s false e2 (gapT [d] [s0] (rowIn d r 4) (p+q) g1) w)
   by (rewrite Z0;exact V).
 assert (O2:observed P (rowIn d r 4) s w) by (rewrite Z0;exact O1).
 destruct (read_cleared d s0 (rowIn d r 4) tok _ I0) as (m & y0 & E & B0).
 assert (H:stocked (dP d) (dM d) w).
 { pose proof (fresh_stock (dP d) (dM d) y0 (S (z3 j (p+q))) R (max_width d (proj1 (proj1 A)))
     ltac:(unfold lin3e233_train.z3,j,Pnx,P;lia) (proj1 B0)) as M0.
   unfold stocked. change (visible w) with (visible [lvOf (dP d) (empty_row d (rowIn d r 4) s0 (Z.to_N tok))]).
   rewrite E. exact M0. }
 pose proof (hold_row d r 4 s w (proj1 (proj2 (proj1 (proj1 A)))) J O2 H) as P5.
 exists w,y0,(gapT [d] [s0] (rowIn d r 4) (p+q) g1). split;[exact B0|]. split.
 - exact (conj P5 (conj (row_clock _ _ _ _ _ P5 (ex_intro _ m E)) eq_refl)).
 - apply (lin3h12_route.actions_joinD _ _ 4 0 1 _ _ _ _ true e1 g1 s _ _ _ _ A3).
   exists false,e2,(gapT [d] [s0] (rowIn d r 4) (p+q) g1),w. split;[exact V1|]. repeat split;reflexivity.
Qed.
Lemma route_narrowD d r z y :
 let P:=dP d in let G:=N.of_nat (y-2) in
 RegA P -> spacing (Pnx P) z -> S (Pnx P)+2<=z -> strongPrice z y ->
 routePaid d r 0 -> routeGate d r 5 G /\ narrowSeed (Pnx P) (sentAt d r 5 G).
Proof.
 intros P G R S1 Hz Y [F L].
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 assert (Q:(0<=hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5)) /\
   2*hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5))<=5*4^Z.of_nat (2*S P+2))%Z).
 { exact (conj (proj1 L) (proj1 (proj2 L))). }
 destruct (narrow_return P z y (rowPrice d r 5) (rowPrice d r 6)
    (rowPrice d r 8) (feeAt d r 5) R S1 Hz Y X U W J (proj1 Q) (proj2 Q))
    as [M N].
 split;[|exact N]. split;[exact F|]. split;[exact L|].
 change (p4 (S (Pnx P))<=2*thirdGap (dP d) (savedAt d r 5 G))%Z in M.
 pose proof (four_pos (S (Pnx P))). lia.
Qed.
Theorem route_nineD d r i N p y v :
 let P:=dP d in let q:=PEof P in let j:=S (Pnx P) in let e2:=3+z3 j (p+q) in
 RegA P -> spacing P p -> loneAdmission d r -> initialBill d r -> routePaid d r 0 ->
 5<=N -> e2<=i -> narrowSeed P v ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 exists z u g,narrowSeed (Pnx P) u /\ overRow d r 0 z (singleton (Pnx P) u) /\
   routeActionsD P (rowIn d r) 0 9 false (S p) y (singleton P v) false e2 g z.
Proof.
 intros P q j e2 R S0 A F L HN Cap N0 C.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (route_fiveD d r i N p y v U R S0 A F HN Cap N0 C) as (w & tok & g & Y & E & W).
 destruct (route_narrowD d r (S (z3 j (p+q))) tok R
   ltac:(unfold spacing,lin3e233_train.z3,j,q,PEof,Pnx,P in *;lia)
   ltac:(unfold spacing,lin3e233_train.z3,j,q,PEof,Pnx,P in *;lia) Y L) as [G N1].
 destruct (route_birthD d r _ w false e2 g R G N1 E) as (z & V & D).
 exists z,(sentAt d r 5 (N.of_nat (tok-2))),g. split;[exact N1|]. split.
 - unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact D.
 - exact (lin3h12_route.actions_joinD _ _ 5 0 4 _ _ _ _ _ _ _ _ _ _ _ _ W V).
Qed.
