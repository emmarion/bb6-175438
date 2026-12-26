From L3 Require lin3e221_loop lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e617_path lin3e619_join lin3e647_shift lin3e650_last lin3i14_e636_base lin3i14_e650_root.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e619_join lin3i14_e636_base.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3i14_e636_ports.visits lin3e636_base.clockState.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3i14_e636_ports.visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque rowFund lin3i14_e647_cut.capped rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e647_shift lin3e565_tail lin3e550_first lin3i14_e636_base.
Local Open Scope nat_scope.
Local Transparent rowFund lin3i14_e647_cut.capped rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3i14_e650_root.
Local Open Scope nat_scope.
Local Opaque rowIn present lin3e570_chain.overRow.
From L3 Require Import lin3e650_last.
Lemma caller_limit n ds d r m f y x :
 let k:=level n in let j:=thirdLength m in
 7<=k -> firstPrice k x -> 9<=m ->
 clockAt ds m<=x -> due (ds++[(d,r)]) j ->
 hasLimit n ds d r m -> (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 hasLimit n (ds++[(d,r)]) f y j.
Proof.
 intros k j K X M L W [V Stop] F.
 pose proof (third_tail m M) as T. fold j in T. split.
 - refine (clock_visits n _ _ _ _ x K X _ W).
   rewrite clock_snoc. exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ (proj1 T)) L).
 - intros R w c (s & B & C & Y) _.
   destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & _).
   rewrite clock_snoc in B,Y.
   apply (residual n d r _ m (thirdDate j) R z c (proj1 V) Stop T F P ltac:(rewrite E;reflexivity)).
   exists s. exact (conj B (conj H Y)).
Qed.
