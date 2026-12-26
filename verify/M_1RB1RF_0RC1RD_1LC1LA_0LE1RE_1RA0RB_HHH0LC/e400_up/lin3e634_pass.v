From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e583_pass lin3e20_zone lin3e230_cost lin3e274_return lin3e288_class lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e551_read lin3e552_scan lin3e558_quiet lin3e561_cash lin3e565_pass lin3e582_flow lin3e582_route lin3e582_tick lin3e630_odd lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e583_lift lin3e633_marker lin3e539_unwind lin3e299_loose.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition marked P r z C x v w :=
 exists ds ss,markerPlan P ds ss r C x v /\ z=zoneT ds ss [loose C v] /\ w=refill ds ss r 2.
Lemma marker_transfer d r rs x g gf C y u t v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 marked (Pnx P) (further P x g gf) t C y u v ->
 exists w m,marked P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) C y u w /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ List.tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split.
 { destruct V as (ds & ss & T & -> & ->).
   pose proof (proj2 (proj2 B)) as J0.
   exists (d::ds),((rs,sixGap P,Some g,Some gf)::ss).
   unfold P in *. rewrite J0 in L,T |- *.
   split;[exact (to_marker _ _ _ _ _ _ _ _ _ _ _ (conj B (conj (conj eq_refl F) (conj L A))) T)|].
   split;[reflexivity|]. cbn [refill]. unfold afterCarry. rewrite J0. reflexivity. }
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem marked_four d r h G z C0 y u t v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 marked (Pnx (dP d)) (sentAt d r h G) t C0 y u v ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 false 0 z false 0 s /\
   marked (dP d) (rowIn d r (h+3)) s C0 y u w /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z false 0 (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (marker_transfer d _ _ _ _ _ C0 y u t v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
