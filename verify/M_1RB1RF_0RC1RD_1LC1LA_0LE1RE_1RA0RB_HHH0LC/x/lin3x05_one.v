From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e288_reserve lin3e34_tr lin3e41_tow lin3e42_fast lin3e504_hist lin3e505_pay lin3e525_plan lin3e525_tick lin3e549_bounds lin3e558_quiet lin3e570_row lin3e573_order lin3e577_tick lin3e578_move lin3e594_prefix lin3e668_law lin3e669_align lin3e669_entry lin3e669_origin lin3e671_law lin3e716_fields lin3e716_rear lin3e720_land lin3e720_second lin3e735_fee lin3e772_bounds lin3e786_fields lin3e786_switch lin3e91_chain lin3r_rules lin3v09_root lin3v09_scan lin3v12_slot lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e549_bounds lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e288_reserve lin3e558_quiet lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap save.
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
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
Local Open Scope nat_scope.
Local Opaque lin3e644_row.rowFacts lin3e644_drive.depthTests.
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
From L3 Require Import lin3e42_fast.
Local Open Scope nat_scope.
Local Opaque lin3e650_root.hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e650_root.hasLimit lin3e636_ports.visits present.
Local Opaque lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge.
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
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e668_law lin3e504_hist lin3e505_pay lin3e525_plan lin3e257_measured lin3e259_index lin3e594_prefix.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e669_origin lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
From L3 Require Import lin3e669_align lin3e578_move lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due upperP rootLen passGaps lin3e661_place.installed.
From L3 Require Import lin3e669_entry.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e577_tick lin3e558_quiet.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent present.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL lin3e9_unit.KR lin3e9_unit.AP valueAt.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent passGaps valueAt lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e672_lean.walks.
Local Open Scope nat_scope.
Local Transparent lin3e664_head.pays.
Local Open Scope nat_scope.
Local Opaque lin3e675_turn.canTurn.
Local Open Scope nat_scope.
Local Opaque lin3e675_zero.fitsRow.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e578_head.rootCall lin3e437_six.secondD lin3e636_base.clockState lin3e668_wrap.extended.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e558_idle.rootStock.
From L3 Require Import lin3e594_prefix lin3e669_origin lin3e669_align lin3e669_entry lin3e558_quiet lin3e525_tick lin3e577_tick lin3e578_move lin3e772_bounds lin3e34_tr lin3e668_law lin3e525_plan lin3e259_index lin3e573_order lin3v09_scan.
Import ListNotations.
Local Open Scope nat_scope.
Local Transparent lowD valueAt lin3e544_head.rootShape lin3e558_idle.rootStock.
Local Transparent lin3e672_lean.walks.
From L3 Require Import lin3v09_scan lin3v09_root lin3e288_reserve lin3e772_bounds lin3v12_slot lin3e716_rear lin3e716_fields lin3e720_land lin3e720_second lin3e735_fee lin3e505_pay lin3e786_switch lin3e786_fields.
Local Open Scope nat_scope.
Local Opaque slots.
Local Transparent save.
Definition occBottom k U :=
 let C:=S (rootDate k) in let '(_,G,a,b):=slots k C in originalRear k G a b (secondOut k C U).
Definition occAt n U dst :=
 let k:=level n in let C:=S (rootDate k) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 exists R w,onRoot n R C w dst /\ kept d r C (markerAt 2 C) R w (occBottom k U).
Lemma second_same k C U : 12<=C -> C mod 4<>3 -> secondOut k (S C) U=secondOut k C U.
Proof.
 intros L M. unfold secondOut,secondTail. rewrite (lin3x05_slot.final_same C L M). reflexivity.
Qed.
Lemma root_large k : 7<=k -> 12<=rootDate k.
Proof.
 intro K. destruct (final_bounds k _ K (root_date k K)) as [_ [J _]]. unfold callDate in J. lia.
Qed.
Theorem occupied_one n U c :
 let k:=level n in let C:=rootDate k in
 7<=k -> C mod 4=1 -> occupiedPrice k C -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ occAt n U dst.
Proof.
 intros k C K Ph Price (Arr & Rear & _). pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0). set (m:=markerAt 2 C). set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (lin3x05_slot.slots_step k C K F L12 Ph) as (G0 & a0 & Rich & Pos & S1 & S2).
 rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a b.
 change (upperP k) with P in Rich,S2,At. fold m in S2.
 destruct (root_scan k C K F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New.
 pose proof (proj1 (bottom_ready k K)) as V. fold d r in V.
 pose proof (floor_value d r C m V ltac:(unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia)) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 fold P in Reg,HOG,HKU.
 pose proof (below_ceiling P _ _ Reg (proj2 Price)) as XA. fold d r m in XA.
 pose proof (large_any P (valueAt d r C m) G0 a0 (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (XE:exitPay k C m=valueAt d r C m).
 { unfold exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 rewrite XE in S2.
 assert (Hg:(4100<=hold P G0 a0)%N).
 { pose proof (proj1 (proj2 Fields)) as Stock. apply lin3e558_quiet.read_stock in Stock. destruct Stock as (_ & Hg & _). exact Hg. }
 assert (Act:goesUp P (rowIn d r C) [lvOf P (saved d r C m,sixGap P,Some (hold P G0 a0),None)]
   [lvOf P (saved d r (S C) m,middleFee P (valueAt d r C m),None,Some (save P G0 a0 (valueAt d r C m)))]).
 { intro X. rewrite <-RL. unfold middleFee,save. cbv zeta. rewrite <-LP.
   refine (over_merge d (rowIn d r C) (saved d r C m) (hold P G0 a0) [] X Scan Hg _ _);fold P;rewrite LP.
   - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
     assert (0<=valueAt d r C m)%Z by lia. nia.
   - exact Room. }
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 destruct (free_up n (Fb1R (S n)) T C _ _ c (root_room n C K F) At Act) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold occAt. fold k C d r.
 pose proof (lin3x05_slot.mark_odd C (proj1 Price)) as ME.
 exists T. eexists. split;[exact End|]. rewrite ME. fold m.
 unfold occBottom. fold C. rewrite S2,(second_same k C U L12 ltac:(lia)),<-Out.
 exact (root_kept d r (S C) m _ _ _ T New).
Qed.
