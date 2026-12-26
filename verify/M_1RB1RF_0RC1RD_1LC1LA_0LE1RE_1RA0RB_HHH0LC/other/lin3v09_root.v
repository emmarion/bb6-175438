From L3 Require lin3e11_inv lin3e15_ucls lin3e20_asc lin3e20_zone lin3e221_loop lin3e257_measured lin3e259_index lin3e323_land lin3e34_tr lin3e41_tow lin3e504_class lin3e504_hist lin3e525_plan lin3e525_relay lin3e525_tick lin3e530_ledger lin3e540_touch lin3e544_head lin3e548_count lin3e548_cut lin3e570_row lin3e573_order lin3e578_move lin3e594_prefix lin3e664_solid lin3e669_align lin3e669_origin lin3e672_lean lin3e772_bounds lin3e8_arith lin3e9_inv lin3e9_unit lin3v09_scan.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e540_touch lin3e548_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e20_asc lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e525_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e544_head lin3e530_ledger.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild lin3e584_row.profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e643_bridge.at_frame lin3e642_call.frameRows.
Local Transparent lin3e643_bridge.at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows lin3e640_stop.atTen.
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e650_root.hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e650_root.hasLimit lin3e636_ports.visits present.
Local Opaque lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque lin3e664_head.pays present lin3e666_tail.flexible.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e323_land lin3e504_hist lin3e504_class lin3e525_plan lin3e257_measured lin3e259_index lin3e530_ledger lin3e594_prefix lin3e544_head.
Local Open Scope nat_scope.
Local Transparent rootShape rowIn.
Local Opaque atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e669_origin lin3e664_solid lin3e9_unit lin3e15_ucls lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
From L3 Require Import lin3e669_align lin3e578_move lin3e20_zone lin3e34_tr lin3e525_relay.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP rootLen passGaps lin3e661_place.installed.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent present.
From L3 Require Import lin3e15_ucls lin3e9_inv lin3e8_arith lin3e11_inv.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL KR AP valueAt.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent passGaps valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e672_lean.
Local Open Scope nat_scope.
Local Opaque afterLean behindLean walks.
Local Open Scope nat_scope.
Local Transparent lin3e664_head.pays.
Local Open Scope nat_scope.
Local Opaque lin3e675_turn.canTurn.
Local Open Scope nat_scope.
Local Opaque lin3e675_zero.fitsRow.
Local Open Scope nat_scope.
Local Opaque rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e578_head.rootCall lin3e437_six.secondD lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent rootShape lin3e558_idle.rootStock.
From L3 Require Import lin3e504_class lin3e323_land lin3e594_prefix lin3e664_solid lin3e669_origin lin3e669_align lin3e544_head lin3e525_tick lin3e578_move lin3e772_bounds lin3e8_arith lin3e34_tr lin3e672_lean lin3e548_count lin3e525_plan lin3e15_ucls lin3e20_zone lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index lin3e573_order lin3v09_scan.
Import ListNotations.
Local Open Scope nat_scope.
Local Transparent lowD valueAt rootShape lin3e558_idle.rootStock.
Local Transparent walks.
Definition occupiedPrice k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 C mod 2=1 /\ mergeRange (dP d) (ue (dcl d)) (valueAt d r C (markerAt 2 C)).
Lemma root_scan k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> lin3e548_cut.firstOver k C -> occupiedPrice k C ->
 overScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F [Odd Rng].
 destruct (bottom_ready k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact (below_ceiling P _ x Reg Rng).
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (bottom_land k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_land k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. split;[|split;[exact Rng|]].
   + unfold x,d,r. rewrite bottom_price by lia.
     exact (proj2 (marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
   + unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
Lemma root_room n C :
 let k:=level n in 7<=k -> lin3e548_cut.firstOver k C -> lin3e578_move.roomAt n C.
Proof.
 intros k K F. assert (Z0:0<C) by (pose proof (bottom_age k C K F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(fold k;lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia. exact Room.
Qed.
Local Transparent rootShape lin3e558_idle.rootStock.
Lemma walk_tail C x w R pre B post T :
 runsZ C w R=runsZ C pre B -> walks C x pre B post T -> walks C x w R post T.
Proof.
 intros E W X G s m A F V l L. unfold Arr,denZ at 1. rewrite E. exact (W X G s m A F V l L).
Qed.
Local Opaque walks.
Local Transparent atDate.
Lemma root_cash k C : 6<=k -> rowIn (lowD k 3) (lin3e504_hist.due k 0) C=atDate k C.
Proof. intro K. rewrite bottom_cash by exact K. rewrite amount_at. unfold atDate. reflexivity. Qed.
Local Opaque atDate.
Lemma root_room' n C :
 let k:=level n in 7<=k -> lin3e548_cut.firstOver k C -> lin3e525_relay.roomAt n C.
Proof.
 intros k K F. pose proof (root_room n C K F) as Rm.
 unfold lin3e578_move.roomAt in Rm. unfold lin3e525_relay.roomAt. exact Rm.
Qed.
