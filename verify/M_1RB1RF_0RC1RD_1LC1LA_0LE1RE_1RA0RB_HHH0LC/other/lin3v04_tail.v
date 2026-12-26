From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e308_test lin3e35_kap lin3e368_origin lin3e700_space lin3e701_range lin3e787_after lin3e787_pair lin3e787_stop lin3e92_inv lin3f01_site lin3r_rules lin3v02_merge lin3v04_base.
From L3 Require Import lin3e92_inv.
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
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e308_test lin3e368_origin lin3e92_inv lin3e35_kap lin3e700_space lin3e787_after lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3f01_site lin3e701_range lin3v02_merge.
Local Open Scope nat_scope.
Theorem tail_merge_base n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (15*deficit ka (j+2) (2+S d)<=352*4^Z.of_nat (PK ka))%Z ->
 pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka j d Room Test Max Site.
 apply (tail_merge_full n q rear c Room Test);[|exact Site].
 destruct (turn_facts n q Room) as (K & J & E & _). fold ka in K,J,E.
 pose proof (four_valid _ _ _ E) as V. fold j d in V.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 apply (lin3v04_base.base_merge ka (j+2) (S d) K V2);[|exact Max].
 destruct Site as (_ & s & m & _ & _ & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 exact (proj1 After).
Qed.
