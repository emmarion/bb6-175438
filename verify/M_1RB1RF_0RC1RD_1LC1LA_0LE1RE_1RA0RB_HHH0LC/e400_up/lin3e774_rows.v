From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e729_inner lin3e767_four lin3e767_rows lin3e768_choose lin3e769_test lin3e771_rows lin3e772_rows lin3e774_choice lin3e774_paid lin3e774_thirdrow.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e729_inner.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows beforeTwo.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e767_four lin3e767_rows.
Local Open Scope nat_scope.
Local Opaque thirdStart aboveSaved.
From L3 Require Import lin3e768_choose.
Local Open Scope nat_scope.
Local Opaque rear.
From L3 Require Import lin3e769_test.
Local Open Scope nat_scope.
Local Transparent aboveSaved.
Local Opaque lin3e771_third.extraThird lin3e766_base.fourthRuns bandCheck.
From L3 Require Import lin3e771_rows lin3e774_paid lin3e774_thirdrow lin3e774_choice.
Local Open Scope nat_scope.
Local Opaque lin3e767_paid.paidThird.
From L3 Require Import lin3e772_rows.
Local Open Scope nat_scope.
Theorem train_return n j w R c :
 let k:=level n in
 7<=k -> thirdTrain k ->
 thirdStart n (aboveSaved k j (k-7-j) w R) c ->
 exists dst,c -[L3]->* dst /\ beforeTwo n (mergeRows k j w R) dst.
Proof.
 intros k K Price Start. unfold mergeRows. destruct (bandCheck k) eqn:G.
 - exact (band_return n _ _ K G Start).
 - pose proof (train_slots k K G Price) as H.
   destruct (needsCarry k).
   + unfold aboveSaved in Start. rewrite above_four in Start.
     exact (two_train n (tailOf k j w R) c K H Start).
   + exact (one_train n _ c K H Start).
Qed.
