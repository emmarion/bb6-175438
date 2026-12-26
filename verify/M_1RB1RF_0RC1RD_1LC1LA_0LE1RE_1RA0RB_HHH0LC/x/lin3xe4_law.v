From BusyCoq Require Individual62 TM.
From L3 Require lin3xe4_site lin3e221_loop lin3e368_origin lin3e36_res lin3e699_guard lin3e700_space lin3e787_stop lin3e91_chain lin3f01_enter lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3r_rules lin3x05_child lin3x05_last lin3x05_site.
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
From L3 Require Import lin3e91_chain lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e368_origin lin3e36_res lin3e700_space lin3e91_chain lin3e787_stop lin3f01_enter lin3f01_site lin3f01_sweep lin3f02_last.
Local Open Scope nat_scope.
Local Opaque lin3f01_trail.headFits lin3f01_trail.tailAt lin3f02_child.atChild lin3e706_single.rearRuns lin3e706_single.finalPlan.
From L3 Require Import lin3f02_site.
Local Open Scope nat_scope.
(* lin3xe4_law: the child's site law over any rear B (twin of lin3x05_law) *)
Theorem site_tailM n B c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 7<=k -> lin3f01_site.tailGuard n q mode -> lin3xe4_site.missSite n B c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (lin3xe4_site.missRear k B) mode dst.
Proof.
 intros k q mode K Guard (Test & Site).
 exact (lin3f01_site.selected_tail n q _ mode c (lin3e700_space.room_to_cross n K) (lin3f01_site.last_room n K) Test Guard Site).
Qed.
Definition siteLawM n mode : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall B c,lin3xe4_site.missSite n B c -> exists dst,c -[tm]->+ dst /\ childSite n q (lin3xe4_site.missRear k B) mode dst.
Theorem miss_site_child n B c :
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 7<=k -> k mod 4=0 ->
 lin3f01_site.tailGuard n q mode -> lin3xe4_site.missSite n B c ->
 exists dst,c -[tm]->+ dst /\ childSite n q (lin3xe4_site.missRear k B) mode dst.
Proof.
 intros k q mode K Four Guard Site.
 destruct (four_single n Four) as (E & One).
 destruct (site_tailM n B c K Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (turn_facts n q (room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:firstIndex false h=i0K k+a).
 { rewrite Ea. unfold trailIndex,pairBase,firstIndex,origin in *. lia. }
 destruct (tail_child n (Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem miss_law_guard n mode :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=mode -> lin3f01_site.tailGuard n q mode -> siteLawM n mode.
Proof.
 intros k q K Four Cs Guard B c Site. rewrite <-Cs in *.
 exact (miss_site_child n B c K Four Guard Site).
Qed.
