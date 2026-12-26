From L3 Require lin3e41_tow lin3e626_kind lin3i14_e637_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e41_tow.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
From L3 Require Import lin3i14_e637_law.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Opaque lin3e635_stream.through_age lin3e572_step.nextRow lin3e537_cross.loneAdmission lin3e42_fast.RegA.
Inductive pathWidth (f:nat->ldat) : nat -> nat -> suffixKind -> nat -> suffixKind -> nat -> Prop :=
| width_here i s p : pathWidth f i 0 s p s p
| width_both i b s p rho t w :
  rho<4 ->
  pathWidth f (S i) b (pairedKind s rho) (pairedSize (dP (f i)) s p rho) t w ->
  pathWidth f i (S b) s p t w.
