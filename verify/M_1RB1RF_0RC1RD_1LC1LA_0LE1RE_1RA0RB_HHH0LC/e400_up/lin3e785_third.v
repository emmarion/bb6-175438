From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e729_inner lin3e767_back lin3e767_four lin3e767_paid lin3e768_choose lin3e769_test lin3e771_rows lin3e771_third lin3e774_choice lin3e774_paid lin3e774_thirdrow lin3e775_choice lin3e775_paid lin3e776_pair lin3e777_choice lin3e777_pair.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
From L3 Require Import lin3e767_four lin3e767_back.
Local Open Scope nat_scope.
Local Opaque aboveRuns lin3e636_base.clockState lin3e20_zone.runsZ.
From Coq Require Import String.
From L3 Require Import lin3e729_inner lin3e777_choice.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque beforeTwo lin3e687_row.dbAt.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e767_paid lin3e768_choose lin3e769_test lin3e771_third lin3e771_rows lin3e774_choice lin3e774_paid lin3e774_thirdrow lin3e775_choice lin3e775_paid lin3e776_pair lin3e777_pair.
Local Open Scope nat_scope.
Local Opaque thirdStart aboveRuns takeShort thirdSwitch.
Definition fromThird k z T :=
 let A:=aboveRuns k z T in
 if takeShort k then (if needsCarry k then doubleThird k A else shortThird k A)
 else if bandCheck k then rear k A
 else if needsCarry k then extraThird k (behind k z T) else paidThird k A.
Theorem third_return n z T c :
 let k:=level n in
 7<=k -> thirdSwitch k -> thirdStart n (aboveRuns k z T) c ->
 exists dst,c -[L3]->* dst /\ beforeTwo n (fromThird k z T) dst.
Proof.
 intros k K Price Start. pose proof (choose_switch k K Price) as Test.
 unfold fromThird. destruct (takeShort k).
 - exact (both_phases n _ c K Test Start).
 - destruct (bandCheck k) eqn:G.
   + exact (band_return n _ _ K G Start).
   + pose proof (train_slots k K G Test) as H.
     destruct (needsCarry k).
     * rewrite above_four in Start. exact (two_train n (behind k z T) c K H Start).
     * exact (one_train n _ c K H Start).
Qed.
