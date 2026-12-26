From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e729_inner lin3e764_law lin3e767_four lin3e767_law lin3e767_rows lin3e769_entry lin3e769_rows lin3e774_rows lin3e775_choice lin3e776_step lin3e777_choice lin3e777_pair.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e729_inner.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e764_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows beforeTwo lin3e764_map.cutoffZ lin3e684_advance.afterSweep lin3e682_law.atCutoff lin3e765_rows.preservedZ lin3e655_edge.lastTail.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e767_four lin3e767_rows.
Local Open Scope nat_scope.
Local Opaque thirdStart aboveSaved.
From L3 Require Import lin3e767_law.
Local Open Scope nat_scope.
Local Opaque lin3e768_choose.rear.
From L3 Require Import lin3e769_rows lin3e769_entry.
Local Open Scope nat_scope.
Local Transparent aboveSaved.
Local Opaque lin3e771_third.extraThird lin3e766_base.fourthRuns lin3e769_test.bandCheck.
Local Open Scope nat_scope.
Local Opaque lin3e772_rows.mergeRows.
From L3 Require Import lin3e774_rows lin3e775_choice lin3e777_pair lin3e777_choice lin3e776_step.
Local Open Scope nat_scope.
Local Opaque takeShort lin3e775_paid.shortThird thirdSwitch.
Definition switchPrices k j := AbovePrices k j /\ thirdSwitch k.
Theorem switch_return n j w R c :
 let k:=level n in
 7<=k -> thirdSwitch k ->
 thirdStart n (aboveSaved k j (k-7-j) w R) c ->
 exists dst,c -[L3]->* dst /\ beforeTwo n (shortRows k j w R) dst.
Proof.
 intros k K Price Start. pose proof (choose_switch k K Price) as Test.
 unfold shortRows. destruct (takeShort k).
 - exact (both_phases n _ c K Test Start).
 - exact (train_return n j w R c K Test Start).
Qed.
Theorem return_switch n j src D :
 history n j src D -> switchPrices (level n) j -> shortReturn n j src D.
Proof.
 intros [K (c & P & Ten)] [[Base High] Test]. set (k:=level n) in *.
 destruct (info_to_third n j (k-7-j) c D ltac:(fold k;lia) Ten Base High)
   as (R & w & site & a & Data & Keep & Tail & Visit & Pin & Move & Start).
 destruct (switch_return n j w R a ltac:(fold k;lia) Test Start) as (mid & Step & Done).
 exists c,R,(shortRows k j w R),site,mid.
 split;[exact P|]. split;[exact Ten|]. split;[exact Visit|].
 split;[exact (exact_shift n j R site K Tail Pin)|]. split;[exact Tail|].
 split;[exists w;exact (conj eq_refl (conj Keep Data))|].
 exact (conj (evstep_trans _ _ _ _ Move Step) Done).
Qed.
