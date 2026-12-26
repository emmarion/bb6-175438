From L3 Require lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_tail lin3e566_law lin3e570_row lin3e584_plan lin3e584_row lin3e634_seed lin3e636_ports lin3e653_find lin3e653_site lin3e653_start lin3e658_general lin3e664_prefix lin3e665_align lin3e666_tail lin3e650_root lin3e653_start.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn visits lin3e637_credit.readyChild lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e643_bridge.at_frame lin3e642_call.frameRows.
Local Transparent lin3e643_bridge.at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows lin3e640_stop.atTen.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e566_law lin3e565_tail lin3e41_fin lin3e39_inst.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lamT kapT thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund profile amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e650_root.hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find lin3e653_start lin3e653_site.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e650_root.hasLimit visits present.
Local Opaque stamp limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY fourthAge.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
From L3 Require Import lin3e658_general.
Local Open Scope nat_scope.
Local Opaque profile.
From L3 Require Import lin3e664_prefix lin3e665_align lin3e666_tail.
Local Open Scope nat_scope.
Local Opaque present flexible.
Local Open Scope nat_scope.

Local Open Scope nat_scope.
Local Opaque profile rowFund.
Local Open Scope nat_scope.

Section ReturnThroughRows.
Variable test : ldat -> Z -> nat -> nat -> nat -> Prop.
Definition lowerTests k :=
 test (d4K k 0 0 0) (thirdValue k 0) 2 (thirdLength (horizonX k)) (horizonY k).
Definition baseTests k :=
 lowerTests k /\ test (profile k 0) (amount k 0) 3 (thirdLength (horizonY k)) (fourthAge k).
Fixpoint higherTests k z b r m :=
 match b with
 | 0=>True
 | S a=>
   let d:=profile k z in let h:=lin3e653_site.stride z in let u:=limitAt d r m in
   test d r (3+z) m u /\
   higherTests k (S z) a (next_input d r h) ((u-h-4)/4)
 end.
Definition allTests k :=
 baseTests k /\ higherTests k 1 (k-7) (amount k 1) (thirdLength (fourthAge k)).


Local Opaque lin3e642_call.frameRows fourthSite amount.
End ReturnThroughRows.
