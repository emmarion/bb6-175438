From BusyCoq Require Individual62 TM.
From L3 Require lin3e681_map lin3e684_advance lin3e756_seven lin3e756_wide lin3e757_law_run lin3e759_out lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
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
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e727_object.scanning lin3e20_zone.runsZ lin3e584_row.profile lin3e584_plan.amount lin3e738_fund.savedP lin3e738_fund.looseSize lin3e729_law.preservedEdge lin3e738_frame.childExact lin3e729_inner.beforeTwo.
Local Opaque lin3e671_law.rootDate lin3e727_after.afterTwo lin3e729_outer.baseRear lin3e570_row.rowFund lin3e729_slots.oldSlots lin3e735_blank.afterThird lin3e736_fourth.atChild lin3e735_blank.fourthRear.
From L3 Require Import lin3e756_wide lin3e756_seven lin3e681_map lin3e684_advance.
Local Open Scope nat_scope.
Local Opaque lin3e758_meter.tracked afterSweep Wide.
From L3 Require Import lin3e759_out.
Theorem from_second :
 secondBudget ->
 exists r t u T I dst,sizes8 r t u /\ c0 -[tm]->+ dst /\ afterSweep 4 t u T I dst /\
 Wide 4 t u (outGap 4 t u T I) (outDigit t T I) 1 Inner dst.
Proof. intro B. exact (lin3e757_law_run.restore_eight (rows_from_second B)). Qed.
