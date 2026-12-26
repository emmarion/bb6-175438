From BusyCoq Require Individual62 TM.
From L3 Require lin3e108_l1s lin3e221_loop lin3e368_origin lin3e36_res lin3e37_lean lin3e699_guard lin3e700_space lin3e705_end lin3e706_single lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3f01_enter lin3f01_site lin3f01_sweep lin3f02_child lin3f02_last lin3r_rules.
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
From L3 Require Import lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e368_origin lin3e36_res lin3e700_space lin3e787_site lin3e91_chain lin3e787_stop lin3f01_enter lin3e705_end lin3e706_single lin3f01_site lin3f01_sweep lin3f02_child lin3f02_last.
Local Open Scope nat_scope.
Local Opaque lin3f01_trail.headFits lin3f01_trail.tailAt atChild rearRuns finalPlan.
Definition childSite n q rear mode dst :=
 let m:=S n in let k:=level n in
 exists h a t g R,tailData n q rear mode h a t g R /\ (L6K k<=g)%N /\
 atChild m (Fb1R m) (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Lemma four_single n : level n mod 4=0 -> Nat.even (S n)=false /\ leftCount (S n)=1.
Proof.
 intro H0. assert (H:(n+4) mod 4=0) by (replace (n+4) with (level n) by (unfold level;lia);exact H0).
 pose proof (Nat.div_mod_eq (n+4) 4) as D. rewrite H in D.
 set (d:=(n+4)/4) in *.
 assert (M:S n mod 4=1).
 { symmetry. apply (Nat.mod_unique _ 4 (d-1) 1);lia. }
 split;[|apply left_one;right;exact M].
 assert (Z:Nat.odd (S n)=true) by (apply Nat.odd_spec;exists (2*(d-1));lia).
 unfold Nat.odd in Z. destruct (Nat.even (S n));[discriminate|reflexivity].
Qed.
Theorem site_child n U c :
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 7<=k -> k mod 4=0 ->
 tailGuard n q mode -> siteAt n U c ->
 exists dst,c -[tm]->+ dst /\ childSite n q (lastRear k U) mode dst.
Proof.
 intros k q mode K Four Guard Site.
 destruct (four_single n Four) as (E & One).
 destruct (site_tail n U c K Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (turn_facts n q (room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:firstIndex false h=i0K k+a).
 { rewrite Ea. unfold trailIndex,pairBase,firstIndex,origin in *. lia. }
 destruct (tail_child n (Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
