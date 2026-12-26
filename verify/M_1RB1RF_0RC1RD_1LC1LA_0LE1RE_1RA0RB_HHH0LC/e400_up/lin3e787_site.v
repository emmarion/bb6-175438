From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_blocks lin3e221_loop lin3e671_law lin3e696_law lin3e699_guard lin3e700_space lin3e716_rise lin3e720_second lin3e730_pass lin3e786_fields lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_stop lin3e787_visit lin3r_rules.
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
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law lin3e716_rise lin3e786_fields lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e221_blocks lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque secondToll pairSite beforeShift.
Definition selected n q rear mode dst :=
 match mode with
 | CrossOne=>beforeShift n q rear dst
 | _=>pairSite n q rear mode dst
 end.
Definition siteAt n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 rootRear k q (lastRear k U) /\
 (secondToll k=true -> startTwo k (rowBase k U)) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\
 selected n q (lastRear k U) mode dst.
Theorem select_pair n q rear c mode :
 let k:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec k j d mode -> beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ selected n q rear mode dst.
Proof.
 intros k j d Room Test A.
 assert (Next:mode=CrossOne \/ enables k j d).
 { destruct mode;[left;reflexivity| | | | |];right;try exact (proj1 Test).
   exact (proj1 (proj1 Test)). }
 destruct Next as [->|Next].
 - exists c. exact (conj (evstep_refl _ _) A).
 - destruct (reach_pair n q rear c mode Room Test Next A) as (dst & P & End).
   exists dst. split;[exact (progress_evstep _ _ _ P)|].
   destruct mode;try exact End. exfalso. exact (Test Next).
Qed.
Theorem root_site n U c :
 let k:=level n in 7<=k -> rootCase k (rootDate k) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ siteAt n U dst.
Proof.
 intros k K Choice H.
 destruct (root_failure n U c K Choice H) as (mid & Run & Rear & Room & _ & At).
 pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run P)|].
 split;[exact Rear|]. split;[|exact (conj Which End)].
 intro Toll. destruct (proj2 (proj2 H) Toll) as (R & w & _ & Base & _). exact Base.
Qed.
