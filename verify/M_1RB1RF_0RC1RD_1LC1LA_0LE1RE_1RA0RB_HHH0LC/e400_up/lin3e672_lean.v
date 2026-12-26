From L3 Require lin3e103_asc lin3e108_l1 lin3e227_upper lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e657_gap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
Import ListNotations.
From L3 Require Import lin3e41_tow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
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
From L3 Require Import lin3e594_prefix.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e570_row.rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lin3e257_measured.lowD.
From L3 Require Import lin3e227_upper lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e257_measured.lowD valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP passGaps.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.present.
From L3 Require Import lin3e108_l1 lin3e103_asc lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg tollL lin3e9_unit.KR lin3e9_unit.AP valueAt.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent passGaps valueAt tollL.
Definition afterLean d r u h :=
 [(passGaps d r (S u) h++[sixGap (dP d)],@None N,@None N)].
Definition behindLean d r u h K R :=
 let D:=(tollL (dP d)-valueAt d r u h)%Z in
 leanRuns K (dP d-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)) R.
Definition walks P v z R w T :=
 forall X G,AscW P X v G z R (Z.to_N X) w T.
