From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e526_scan lin3e520_gaps lin3e521_scale lin3e558_quiet lin3e558_chain lin3e560_gap lin3e564_small lin3e570_row lin3e570_quiet lin3e570_slots lin3e572_short lin3e281_clear lin3e529_join lin3e582_route lin3e582_flow lin3e582_path lin3e552_scan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition initialBill d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 route (dP d) (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
Lemma route_choice d r rs x g gf p :
 let P:=dP d in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z -> spacing P p ->
 exists w, routeAt P r true (dbHeight P p) [lvOf P (rs,sixGap P,Some g,Some gf)]
    false (dvHeight P p) w /\ observed P r [lvOf P (rs,sixGap P,Some g,Some gf)] w /\ w<>[] /\ tl w=[].
Proof.
 intros P U B <- F J R [A D] Size.
 set (s:=(rs,sixGap P,Some g,Some gf)).
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 exists (newRows [d] [s] r (dbHeight P p)).
 split;[exact (shortAt P r d [] s [] _ eq_refl T (short_fit P p Size))|].
 split;[|split;discriminate || reflexivity].
 unfold newRows. cbn [zoneT cleared]. eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Lemma route_first d r p y :
 let P:=dP d in
 5<=P -> RegA P -> spacing P p -> initialBill d r ->
 strongPrice (dbHeight P p) y -> present d r 1 (fresh y) ->
 exists z w,rowActions P (rowIn d r) 1 3 true (dbHeight P p) (fresh y) true (dbHeight P p) z /\
   present d r 4 z /\ routeAt P (rowIn d r 4) true (dbHeight P p) z false (dvHeight P p) w /\
   observed P (rowIn d r 4) z w /\ w<>[] /\ tl w=[].
Proof.
 intros P U R S0 (F & L & B) Y A.
 destruct (row_three d r 1 (N.of_nat (y-2)) (fresh y) true (dbHeight P p)
    (fun u V=>F u ltac:(lia)) A eq_refl) as (s & W & J & T & D).
 rewrite (row_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite T in Z0.
 assert (C:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(lia))) as K.
 pose proof (low_contact P p y (rowPrice d r 1) (rowPrice d r 2) R S0 Y
    ltac:(unfold P;lia) (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 destruct (route_choice d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (y-2))) p U Q (proj1 (price_position d r 4 M))
    C L B X S0) as (w & V & H).
 exists s,w. split;[exact W|]. split;[exact J|]. rewrite Z0. exact (conj V H).
Qed.
