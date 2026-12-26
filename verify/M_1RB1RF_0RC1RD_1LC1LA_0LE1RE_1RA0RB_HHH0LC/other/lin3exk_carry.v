(* lin3exk_carry (exploration): date 3 mod 4 OFF THE LINE, contact up to 23/4 X (was 4 X in lin3x05_three.occupied_three): the visit merges at the root and carries on into row two.
   Same conclusion (occAt); the route is lin3x93_route.over_route23, the walk lin3xb1_mid.mid_walk23; how row two takes the extra visit is a hypothesis, discharged below in the two known cases. *)
From BusyCoq Require TM.
From L3 Require lin3e667_resume.
From L3 Require lin3e11_inv lin3e127_toti lin3e15_ucls lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e323_base lin3e323_land lin3e34_tr lin3e35_hcr lin3e38_lvl lin3e38_sz lin3e41_tow lin3e437_six lin3e504_class lin3e504_hist lin3e505_pay lin3e507_seq lin3e525_tick lin3e530_ledger lin3e544_head lin3e548_cut lin3e549_bounds lin3e549_second lin3e554_source lin3e557_fields lin3e558_quiet lin3e570_row lin3e573_order lin3e594_prefix lin3e650_second lin3e653_start lin3e658_lower lin3e659_bound lin3e664_prefix lin3e664_solid lin3e665_early lin3e668_law lin3e669_align lin3e669_origin lin3e671_law lin3e672_lean lin3e673_free lin3e695_edge lin3e695_line lin3e695_low lin3e716_fields lin3e716_iter lin3e716_rear lin3e716_turn lin3e720_law lin3e720_second lin3e730_pass lin3e772_bounds lin3e772_index lin3e774_land lin3e774_residue lin3e786_fields lin3e786_switch lin3e8_arith lin3e91_chain lin3e9_inv lin3e9_unit lin3i24_root lin3r_rules lin3v09_root lin3v12_mid lin3x05_carry lin3x05_one lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e549_bounds lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e558_quiet lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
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
From L3 Require Import lin3e38_lvl.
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
From L3 Require Import lin3e437_six lin3e554_source.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_second.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
From L3 Require Import lin3e38_sz.
Local Open Scope nat_scope.
Local Opaque lin3e650_root.hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e650_root.hasLimit lin3e636_ports.visits present.
Local Opaque lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
From L3 Require Import lin3e658_lower.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
From L3 Require Import lin3e664_prefix lin3e665_early.
Local Open Scope nat_scope.
Local Opaque lin3e664_head.pays present lin3e666_tail.flexible.
Local Open Scope nat_scope.
Local Opaque lin3e667_resume.goalAt lin3e667_resume.finish lin3e667_resume.doneBy lin3e667_resume.doneWith.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible secondD lin3e636_base.clockState lin3e667_resume.goalAt.
From L3 Require Import lin3e668_law lin3e659_bound lin3e323_land lin3e504_hist lin3e504_class lin3e505_pay lin3e658_lower lin3e257_measured lin3e259_index lin3e530_ledger lin3e594_prefix lin3e544_head.
Local Open Scope nat_scope.
Local Transparent rootShape rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e669_origin lin3e664_solid lin3e9_unit lin3e15_ucls lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
From L3 Require Import lin3e669_align lin3e323_base lin3e20_zone lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due upperP rootLen passGaps lin3e661_place.installed.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e558_quiet.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Local Transparent present.
Local Open Scope nat_scope.
Local Transparent lin3e667_resume.doneBy lin3e667_resume.doneWith.
From L3 Require Import lin3e15_ucls lin3e38_sz lin3e9_inv lin3e8_arith lin3e11_inv.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL KR AP valueAt.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent passGaps valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e672_lean lin3e673_free.
Local Open Scope nat_scope.
Local Opaque afterLean behindLean walks.
Local Open Scope nat_scope.
Local Transparent lin3e664_head.pays.
Local Open Scope nat_scope.
Local Opaque lin3e675_turn.canTurn.
Local Open Scope nat_scope.
Local Opaque lin3e675_zero.fitsRow.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e578_head.rootCall secondD lin3e636_base.clockState lin3e668_wrap.extended.
Local Open Scope nat_scope.
Local Transparent rootShape lin3e558_idle.rootStock.
From L3 Require Import lin3e504_class lin3e323_land lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e669_origin lin3e669_align lin3e673_free lin3e558_quiet lin3e544_head lin3e525_tick lin3e772_bounds lin3e772_index lin3e8_arith lin3e34_tr lin3e672_lean lin3e668_law lin3e38_sz lin3e15_ucls lin3e20_zone lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index lin3e573_order lin3e658_lower lin3e665_early lin3e653_start.
Import ListNotations.
Local Open Scope nat_scope.
Local Transparent lowD valueAt rootShape lin3e558_idle.rootStock.
Local Transparent walks.
From L3 Require Import lin3v09_root lin3e35_hcr lin3e127_toti lin3e772_bounds lin3e716_rear lin3e716_turn lin3e716_iter lin3e716_fields lin3e720_law lin3e505_pay lin3e730_pass lin3e786_switch lin3e786_fields lin3v12_mid lin3e774_residue lin3e774_land lin3e720_second lin3x05_slot lin3x05_one.
Local Open Scope nat_scope.
Local Opaque lin3e720_land.slots.
Local Transparent lin3e288_reserve.save.
From L3 Require Import lin3e695_edge lin3e695_low lin3e695_line lin3e549_second.
From L3 Require Import lin3x05_three.
From L3 Require lin3x93_route lin3xb1_mid lin3xb1_again.
Theorem occupied_three23 n U c :
 let k:=level n in let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 7<=k -> C mod 4=3 -> mergePrice k C -> (1024*4^Z.of_nat (upperP k)*x+256*4^Z.of_nat (upperP k)+8<=5888*(4^Z.of_nat (upperP k)*4^Z.of_nat (upperP k)))%Z -> (exists w T,walks (dP (secondD k)) (rowIn (secondD k) (initialUpper k) (S (finalCall C))) [] (secondOut k C U) w T /\ runsZ (dP (secondD k)) w T=secondOut k (S C) U) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ occAt n U dst.
Proof.
 intros k C x K Ph Price X4 Toll (Arr & Rear & _). pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 pose proof (lin3i24_root.third_slots k C ltac:(lia) L12 Ph) as S1. cbv zeta in S1.
 set (u:=S (finalCall C)) in *. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b.
 pose proof (lin3x05_carry.call_date C L12 Ph) as CD. fold u in CD.
 assert (EM2:S (S (lin3e557_fields.rootAge u))=m) by exact EM.
 destruct (root_mid k C K F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New. fold x in LP.
 assert (XE:exitPay k (callDate u) (S (S (lin3e557_fields.rootAge u)))=x).
 { rewrite <-CD,EM2. unfold x,exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 pose proof F as Fu. rewrite CD in Fu.
 pose proof (lin3x93_route.over_route23 k u K Fu) as Rt. cbv zeta in Rt. rewrite XE in Rt. specialize (Rt X4).
 pose proof (lin3x05_carry.over_third k u K Fu) as TG.
 pose proof (lin3x05_carry.over_amount k u K Fu) as Amt. cbv zeta in Amt. rewrite XE in Amt.
 pose proof (lin3x05_carry.over_token k u K) as Tok. cbv zeta in Tok. rewrite XE in Tok.
 change (upperP k) with P in Rt,TG,Amt,Tok,At.
 pose proof (proj1 (proj2 Fields)) as Stock. fold d r m in Stock. change (upperP k) with P in Stock.
 apply lin3e558_quiet.read_stock in Stock.
 assert (Row:lin3xb1_mid.midRow23 d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u)).
 { split;[exact Scan|]. split;[exact Stock|].
   pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Scan)))))) as Ou. cbv zeta in Ou.
   fold P in Ou. rewrite LP in Ou. rewrite <-Ou. exact (conj Rt TG). }
 destruct Toll as (w & Tail & Act2 & Eq2). fold u in Act2.
 change (walks (Pnx P) (rowIn (secondD k) (initialUpper k) u) [] (secondOut k C U) w Tail) in Act2.
 rewrite <-Amt in Act2.
 pose proof (lin3xb1_mid.mid_walk23 d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u) [] (secondOut k C U) w Tail Row
   ltac:(fold P;rewrite LP;exact Act2)) as Up.
 fold P in Up. unfold afterCarry in Up. rewrite RL,LP in Up. change (lin3e720_law.placed k u) with (lin3e507_seq.fee k (lin3e557_fields.rootAge u)) in Up at 2.
 rewrite Tok in Up. unfold d,r in Up. rewrite (root_cash k C ltac:(lia)) in Up. fold d r in Up.
 pose proof (root_room' n C K F) as Rm. rewrite Out in At.
 destruct (free_walk n (Fb1R (S n)) (secondOut k C U) C _ c Tail _ Rm At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold occAt. fold k C d r. rewrite (mark_odd C (proj1 Price)). fold m.
 exists Tail. eexists. split;[exact End|]. split;[exact New|].
 unfold occBottom. fold C. rewrite (lin3x05_carry.slots_next k C L12 Ph). fold u. unfold originalRear. cbn [lvOf runsZ runsA runsB].
 rewrite split_trail. f_equal. change (upperP k) with P. change (dP (secondD k)) with (Pnx P) in Eq2. fold P. rewrite Eq2.
 replace (Z.to_N (normalGap k (S u)+2)-2)%N with (Z.to_N (normalGap k (S u))) by lia. reflexivity.
Qed.
From L3 Require lin3e773_lower lin3e773_retry lin3e20_asc lin3e774_merge lin3e20_zone lin3w43_root lin3xe3_root lin3e525_tick.
From L3 Require Import lin3r_rules lin3e34_tr lin3e9_inv lin3e17_valb lin3e525_tick lin3e15_ucls lin3e223_place lin3e41_tow.
(* the merge condition holds in the whole range of retryPrice (15 A <= 112 X, or 8X+3P+12 <= A with 15 A <= 352 X): below 16X+3P the head goes back to the block edge first, then merges *)
Lemma retry_at_merges d x : LvD d -> RegSz (dP d) -> (x mod mZ (dh d)=dc d)%Z -> lin3e773_lower.retryPrice d x -> lin3v12_mid.mergesAt d x.
Proof.
 intros D R Res Pr a b C.
 destruct (lin3e773_retry.retry_merge d x a b (sixGap (dP d)-ue (dcl d))%N [] [] a b D R Pr Res
   (lin3e20_asc.crosses_nil _ _ _ _ (proj1 C)) C) as (j & m & H & rho & v & (_ & _ & Run) & M & Cost).
 exists rho,v. split;[|exact Cost]. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100%N 0inf 0inf M ltac:(clear;lia)))).
 - intros g l rr Hg. refine (evstep_progress_trans _ _ _ _ (Run l _) _).
   exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l rr M Hg))).
Qed.
Lemma high_merges k C : 7<=k -> lin3e548_cut.firstOver k C -> lin3w43_root.highPrice k C -> mergePrice k C.
Proof.
 intros K F [Odd Pr]. destruct (root_digit k C K F Odd) as [Res _].
 destruct (bottom_ready k K) as [V _]. pose proof V as (Lv & Reg & _).
 split;[exact Odd|]. split;[exact (retry_at_merges _ _ Lv Reg Res Pr)|exact (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr))].
Qed.
