From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e223_token lin3e224_class lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e700_space lin3e712_rest lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3r_rules lin3v09_head.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3v09_head.
Lemma room_more k i t g g' : (g<=g')%N -> exactRoom k i t g -> exactRoom k i t g'.
Proof. unfold exactRoom. intros L H. lia. Qed.
Definition roomGuard n q mode :=
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in
 match mode with
 | CrossThree=>headFits n (S (S k)) (S d) \/
    exactRoom ka (i0K ka+(trailIndex ka (S (S k))-2)) (S d) (L6K ka)
 | CrossFour=>headFits n (S (S (S k))) (S (S d)) \/
    exactRoom ka (i0K ka+(trailIndex ka (S (S (S k)))-2)) (S (S d)) (L6K ka)
 | _=>tailGuard n q mode
 end.
Lemma guard_room n q mode : tailGuard n q mode -> roomGuard n q mode.
Proof. destruct mode;intro H;try exact H;left;exact H. Qed.
Theorem tail_three_room n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 roomGuard n q CrossThree -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 cbv beta iota zeta delta [roomGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+2) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (returned_trail n (S (S k)) (S d) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 assert (Fits:forall g,(L6K ka<=g)%N -> headFits n (S (S k)) (S d) \/ exactRoom ka i (S d) g).
 { intros g0 P0. destruct Guard as [G|G];[left;exact G|right]. fold a i in G. exact (room_more _ _ _ _ _ P0 G). }
 destruct (finish_cross_room n l (S (S k)) a (S d) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price (Fits _ Pay) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S k)),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_four_room n q rear c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossFour ->
 roomGuard n q CrossFour -> pairSite n q rear CrossFour c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossFour dst.
Proof.
 intros ka Room Room2 Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & _ & _ & Bad).
 cbv beta iota zeta delta [roomGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with (S (S (S k))) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S (S k)))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+4) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ej. replace (S (S d)+1) with (2+S d) by lia. apply V. lia. }
 destruct (placed_trail n (S (S (S k))) (S (S d)) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 assert (Fits:forall g,(L6K ka<=g)%N -> headFits n (S (S (S k))) (S (S d)) \/ exactRoom ka i (S (S d)) g).
 { intros g0 P0. destruct Guard as [G|G];[left;exact G|right]. fold a i in G. exact (room_more _ _ _ _ _ P0 G). }
 destruct (finish_cross_room n l (S (S (S k))) a (S (S d)) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price (Fits _ Pay) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S (S k))),a,(S (S d)). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem selected_tail_room n q rear mode c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) mode -> roomGuard n q mode ->
 selected n q rear mode c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros ka Room Room2 Test Guard Site. destruct mode;cbn [selected] in Site.
 - exact (tail_one n q rear c Room Test Guard Site).
 - exact (tail_two n q rear c Room Test Guard Site).
 - exact (tail_merge n q rear c Room Test Guard Site).
 - exact (tail_three_room n q rear c Room Test Guard Site).
 - exact (tail_four_room n q rear c Room Room2 Test Guard Site).
 - destruct Guard.
Qed.
