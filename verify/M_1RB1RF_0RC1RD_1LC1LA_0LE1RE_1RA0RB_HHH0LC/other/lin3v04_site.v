From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e35_kap lin3e368_origin lin3e699_guard lin3e700_space lin3e701_range lin3e787_site lin3e787_stop lin3e787_visit lin3f01_site lin3r_rules lin3v04_tail.
Local Open Scope Z_scope.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e368_origin lin3e35_kap lin3e700_space lin3e787_site lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3f01_site lin3e701_range.
Local Open Scope nat_scope.
Theorem site_merge_base n U c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> chooseStop k q=MergeTwo ->
 (15*deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k))%Z ->
 siteAt n U c ->
 exists dst,c -[tm]->* dst /\ tailSite n q (lastRear k U) MergeTwo dst.
Proof.
 intros k q j d K Stop Max (_ & _ & Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q _ c (room_to_cross n K) Test Max Site).
Qed.
