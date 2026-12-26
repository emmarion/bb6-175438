From L3 Require lin3e223_place lin3e257_forget lin3e257_measured lin3e259_index lin3e504_hist lin3e505_clock lin3e573_order lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e257_forget.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e570_row.rowPrice capital.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD.
From L3 Require Import lin3e504_hist lin3e257_measured lin3e259_index.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e570_row.rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e9_unit lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.present.
From L3 Require Import lin3e505_clock lin3e257_forget.
Local Open Scope nat_scope.
Local Transparent lin3e540_touch.atDate.
Local Opaque lowD.
Definition rootEmpty k C :=
 C mod 2=0 /\ (valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C)<=AP (upperP k))%Z.
Lemma phase_blank C m G a b :
 ordinary C (m,G,a,b) -> C mod 2=0 -> a=None.
Proof.
 intros [H _] E. destruct a;[|reflexivity]. unfold lin3e259_index.clockAt in H.
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
 destruct b;cbn [phaseR] in H;lia.
Qed.
Local Transparent lowD.
