From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_blocks lin3e221_loop lin3e671_law lin3e696_law lin3e699_guard lin3e700_space lin3e716_rise lin3e720_second lin3e730_pass lin3e786_fields lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_stop lin3e787_visit lin3r_rules lin3xi2_seed lin3xi2_rear lin3xi2_shift lin3e787_site.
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
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law lin3e716_rise lin3e786_fields lin3xi2_seed lin3xi2_rear.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRearB lin3e712_rest.previousGaps.
From L3 Require Import lin3e221_blocks lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3xi2_shift lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque secondToll pairSite beforeShift.
(* lin3xi2_site (gen_site.py): lin3e787_site, bottom a variable *)
Definition siteB n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 rootRear k q (lastRearB k U) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\
 lin3e787_site.selected n q (lastRearB k U) mode dst.
Theorem root_siteB n U c :
 let k:=level n in 7<=k -> rootCase k (rootDate k) -> atRootB n U c ->
 exists dst,c -[tm]->+ dst /\ siteB n U dst.
Proof.
 intros k K Choice H.
 destruct (root_failureB n U c K Choice H) as (mid & Run & Rear & Room & _ & At).
 pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (lin3e787_site.select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run P)|].
 exact (conj Rear (conj Which End)).
Qed.
