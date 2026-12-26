From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e699_guard lin3e787_site lin3e787_stop lin3e787_visit lin3f01_site lin3r_rules lin3v04_band lin3v04_site.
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
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e787_site lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3f01_site.
Local Open Scope nat_scope.
Theorem site_merge_band n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> lin3v04_band.fullBand k q -> siteAt n U c ->
 exists dst,c -[tm]->* dst /\ tailSite n q (lastRear k U) MergeTwo dst.
Proof.
 intros k q K B Site.
 exact (lin3v04_site.site_merge_base n U c K (lin3v04_band.full_stop _ _ B) (lin3v04_band.full_deficit k K B) Site).
Qed.
