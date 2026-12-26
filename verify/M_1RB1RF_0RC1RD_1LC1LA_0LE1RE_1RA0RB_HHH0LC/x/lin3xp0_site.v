From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e223_token lin3e224_class lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e700_space lin3e712_rest lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3r_rules lin3v09_head.
From L3 Require lin3v09_site lin3e220_choice.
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
(* lin3xp0_site: from the pair's place to the trail for CrossThree with the room asked in CrossThree's OWN closing gap g = countM + 3 (the gap tailData delivers),
   instead of the six-gap of lin3v09_site.roomGuard.  Copy of lin3v09_site.tail_three_room; only the room changes. *)
Definition threeRoom n q :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 headFits n (S (S k)) (S d) \/
 exactRoom ka (i0K ka+(trailIndex ka (S (S k))-2)) (S d) (N.of_nat (lin3e220_choice.countM ka (j+2) (S (2+d))+3)).
Theorem tail_three_strip n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 threeRoom n q -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 unfold threeRoom in Guard. cbv zeta in Guard. fold ka k d j in Guard.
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
 match type of Pay with (_ <= ?g0)%N => assert (Fits:headFits n (S (S k)) (S d) \/ exactRoom ka i (S d) g0)
   by (destruct Guard as [G|G];[left;exact G|right;fold a i in G;exact G]) end.
 destruct (finish_cross_room n l (S (S k)) a (S d) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S k)),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
