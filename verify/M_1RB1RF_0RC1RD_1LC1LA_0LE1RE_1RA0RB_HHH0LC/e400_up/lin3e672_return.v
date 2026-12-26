From L3 Require lin3e11_inv lin3e530_ledger lin3e594_prefix lin3e657_gap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv.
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
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e530_ledger.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital.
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
From L3 Require Import lin3e530_ledger lin3e594_prefix.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e570_row.rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date lin3e573_order.valueAt lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent lin3e257_measured.lowD lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP passGaps.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.present.
From L3 Require Import lin3e11_inv lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL lin3e9_unit.KR lin3e9_unit.AP lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Transparent passGaps lin3e573_order.valueAt lin3e227_upper.tollL.
Local Open Scope nat_scope.
Lemma pass_more d r u h :
 passGaps d r u (S h)=passGaps d r u h++[gapAt d r u h].
Proof.
 unfold passGaps,saved,ledger,tagged,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.
