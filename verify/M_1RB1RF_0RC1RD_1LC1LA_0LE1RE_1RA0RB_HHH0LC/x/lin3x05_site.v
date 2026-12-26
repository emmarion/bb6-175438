From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e525_bridge lin3e526_path lin3e540_touch lin3e548_cut lin3e570_row lin3e573_order lin3e669_align lin3e669_entry lin3e669_first lin3e669_origin lin3e671_law lin3e672_lean lin3e673_left lin3e695_base lin3e696_return lin3e696_rise lin3e696_room lin3e699_bound lin3e699_close lin3e699_guard lin3e700_space lin3e712_rest lin3e716_iter lin3e716_rear lin3e716_turn lin3e720_second lin3e730_pass lin3e786_fields lin3e786_switch lin3e787_shift lin3e787_site lin3e787_stop lin3e91_chain lin3r_rules lin3v09_root lin3x05_one lin3x05_slot lin3x05_three.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e526_path lin3e540_touch lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3e20_zone lin3e41_tow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size atDate freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt atDate freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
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
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e504_hist lin3e257_measured lin3e259_index.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rowIn.
Local Opaque atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e669_origin lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
From L3 Require Import lin3e669_align lin3e20_zone.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due upperP rootLen lin3e594_prefix.passGaps lin3e661_place.installed.
From L3 Require Import lin3e669_entry.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e669_first.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent present.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL lin3e9_unit.KR lin3e9_unit.AP valueAt.
Local Open Scope nat_scope.
Local Transparent lin3e594_prefix.passGaps valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e672_lean.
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
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e578_head.rootCall lin3e437_six.secondD lin3e636_base.clockState lin3e668_wrap.extended.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e558_idle.rootStock.
From L3 Require Import lin3e696_return lin3e669_origin lin3e669_align lin3e669_first lin3e669_entry lin3e672_lean lin3e20_zone lin3e525_bridge lin3e259_index lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Local Transparent lowD valueAt lin3e544_head.rootShape lin3e558_idle.rootStock.
Local Transparent walks.
From L3 Require Import lin3v09_root lin3e716_rear lin3e716_turn lin3e716_iter lin3e730_pass lin3e786_switch lin3e786_fields lin3e720_second lin3x05_slot lin3x05_one.
Local Open Scope nat_scope.
Local Opaque lin3e720_land.slots.
Local Transparent lin3e288_reserve.save.
From L3 Require Import lin3e673_left lin3e540_touch lin3e700_space lin3e699_guard lin3e699_bound lin3e712_rest lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3e787_stop lin3e787_site lin3e696_rise lin3x05_three.
Local Open Scope nat_scope.
Local Opaque occBottom.
From L3 Require Import lin3e696_room lin3e695_base lin3e699_close.
Local Opaque rootDate lastTurn lastRoom rearAfter lin3e594_prefix.passGaps lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL secondToll lin3e787_pair.pairSite beforeShift lin3e720_land.slots.
Definition occRear k U :=
 let C:=S (rootDate k) in
 rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) (S (lastTurn k-C)) (occBottom k U).
Definition occCase k :=
 let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 (C mod 4=1 /\ occupiedPrice k C) \/
 (C mod 4=3 /\ mergePrice k C /\ (x<=4*4^Z.of_nat (upperP k))%Z /\ secondToll k=true).
Lemma occ_next k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 ->
 forall t,canKeep d r (S C+t) (savedCount d r (S C) (markerAt 2 (S C)) t).
Proof.
 intros d r K F Odd t. destruct (bottom_ready k K) as [V A].
 rewrite (lin3x05_slot.mark_odd C Odd). destruct (root_next k C K F) as [W H].
 refine (keep_later d r (S C) (markerAt 2 C) 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia)) _ W H (root_later k C K F) t).
 unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia.
Qed.
Local Transparent rearAfter.
Theorem occ_visit n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> rootDate k mod 2=1 -> occAt n U c ->
 exists mid Y pre T post,c -[tm]->* mid /\ onRoot n Y q pre mid /\
  walks (upperP k) (atDate k q) pre Y post T /\ runsZ (upperP k) post T=trailRuns (previousGaps k q) (occRear k U).
Proof.
 intros k q K Odd (R & w0 & Start & Old). fold k in Start,Old. set (C:=rootDate k) in *.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 (S C)) in *.
 pose proof (root_date k K) as F. fold C in F. pose proof (occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r m in Ready.
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:S C<q) by (unfold q;lia). set (t:=q-S C).
 assert (D:S C+t=q) by (unfold t;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (run_kept (onRoot n) d r (S C) m R w0 c (occBottom k U) q t (root_split n)
   (root_walker n K) V Rap L Ready Start Old ltac:(lia)) as (T & w & mid & Path & At & I).
 destruct (Ready t) as (M & Fit & Force & Digit & Land). rewrite D in M,Fit,Force,Digit,Land,At,I.
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit) as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 pose proof (root_split n T q w mid Y pre At Eq) as A.
 change (walks (dP d) (rowIn d r q) pre Y post T1) in Act.
 unfold d,r in Act. rewrite (root_cash k q ltac:(lia)) in Act. change (dP (lowD k 3)) with (upperP k) in Act.
 exists mid,Y,pre,T1,post. split;[exact Path|]. split;[exact A|]. split;[exact Act|].
 change (runsZ (upperP k) post T1=trailRuns (previousGaps k q)
      (putRear d r q (savedCount d r (S C) m t) (rearAfter d r (S C) m t (occBottom k U)))) in Out.
 unfold occRear. fold C q t d r m. cbn [rearAfter]. rewrite D. exact Out.
Qed.
Local Opaque previousGaps.
Local Transparent freeAt atDate.
Theorem occ_shift n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> rootDate k mod 2=1 -> occAt n U c ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (occRear k U) dst.
Proof.
 intros k q K Odd H0. destruct (occ_visit n U c K Odd H0) as (c1 & R & z & T & post & Path & H & W & Out).
 fold k q in H,W,Out. unfold onRoot in H.
 pose proof (proj1 (room_to_cross n K)) as L. fold k q in L.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n (Fb1R (S n)) q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 unfold denZ in Gap. rewrite Out in Gap.
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B (conj Gap eq_refl)))).
Qed.
Definition occSite n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 (secondToll k=true -> startTwo k (rowBase k U)) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\ selected n q (occRear k U) mode dst.
Lemma case_odd k : occCase k -> rootDate k mod 2=1.
Proof. intros [(_ & O & _)|(_ & (O & _) & _)];exact O. Qed.
Theorem occ_enter n U c :
 let k:=level n in 7<=k -> occCase k -> atRoot n U c -> exists dst,c -[tm]->+ dst /\ occAt n U dst.
Proof.
 intros k K [(Ph & Price)|(Ph & Price & X & Toll)] A.
 - exact (occupied_one n U c K Ph Price A).
 - exact (occupied_three n U c K Ph Price X Toll A).
Qed.
Theorem occ_site n U c :
 let k:=level n in 7<=k -> occCase k -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ occSite n U dst.
Proof.
 intros k K Case H.
 destruct (occ_enter n U c K Case H) as (c1 & R1 & A1).
 destruct (occ_shift n U c1 K (case_odd k Case) A1) as (mid & R2 & At).
 pose proof (room_to_cross n K) as Room.
 pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 (progress_evstep_trans _ _ _ _ R2 P))|].
 split;[|exact (conj Which End)].
 intro Toll. destruct (proj2 (proj2 H) Toll) as (R & w & _ & Base & _). exact Base.
Qed.
