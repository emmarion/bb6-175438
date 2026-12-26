From BusyCoq Require TM.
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
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible secondD lin3e636_base.clockState.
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
Definition mergePrice k C :=
 let d:=lowD k 3 in let x:=valueAt d (lin3e504_hist.due k 0) C (markerAt 2 C) in
 C mod 2=1 /\ mergesAt d x /\ (x<=AP (dP d))%Z.
Lemma root_digit k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 7<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (valueAt d r C m mod mZ (dh d)=dc d)%Z /\ (0<=valueAt d r C m)%Z.
Proof.
 intros d r m K F Odd. pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m /\ 2*m=S C).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 split.
 - unfold d,r. rewrite bottom_price by lia. exact (proj2 (marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
 - destruct (bottom_ready k K) as [V _]. fold d r in V. pose proof (floor_value d r C m V ltac:(lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). lia.
Qed.
Lemma inside_price k C : 7<=k -> lin3e548_cut.firstOver k C -> occupiedPrice k C -> mergePrice k C.
Proof.
 intros K F [Odd Rng]. destruct (root_digit k C K F Odd) as [D X].
 destruct (bottom_ready k K) as [V _]. pose proof V as (Lv & Reg & _).
 split;[exact Odd|]. split;[exact (inside_at _ _ Lv Reg D X Rng)|exact (below_ceiling _ _ _ Reg Rng)].
Qed.
Lemma middle_price k C :
 let d:=lowD k 3 in let x:=valueAt d (lin3e504_hist.due k 0) C (markerAt 2 C) in
 7<=k -> C mod 2=1 -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x) -> mergePrice k C.
Proof.
 intros d x K Odd M Gd. destruct (bottom_ready k K) as [V _]. pose proof V as (Lv & Reg & _). fold d in Lv,Reg.
 split;[exact Odd|]. split;[exact (middle_at d x Lv Reg M Gd)|].
 fold d x. rewrite (AP_R (dP d) Reg). pose proof (pow4_L (dP d)) as E. destruct M as [_ Hi]. unfold chargeAt in Hi.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia. change (scale (dP d)) with (4^Z.of_nat (dP d))%Z in Hi.
 pose proof (A_big _ Reg). pose proof (n_A _ Reg). lia.
Qed.
Lemma root_mid k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> lin3e548_cut.firstOver k C -> mergePrice k C ->
 midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Odd & Mg & XA).
 destruct (bottom_ready k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 fold d r m in Mg,XA. fold P in XA. set (x:=valueAt d r C m) in *.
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
   fold P a rs. rewrite LP. split;[exact (proj2 (root_digit k C K F Odd))|]. split;[exact Mg|].
   unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
Local Transparent rearAfter.
Theorem second_again k C U :
 let d:=secondD k in let r:=initialUpper k in let m:=finalCall C in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 -> secondToll k=true ->
 exists w T,walks (dP d) (rowIn d r (S m)) [] (secondOut k C U) w T /\ runsZ (dP d) w T=secondOut k (S C) U.
Proof.
 intros d r m K F L12 Ph Toll. set (x:=horizonX k).
 destruct (final_bounds k C K F) as [J _]. fold m x in J.
 pose proof (computed_second k K) as X. fold x in X.
 destruct (proj1 (second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & _).
 assert (V:viable d r) by exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low))).
 pose proof (proj1 (proj2 (extend_second k x K X))) as A.
 pose proof (proj1 (toll_exact k C K F) Toll) as Pay. fold d r m x in Pay.
 pose proof (proj2 (first_iff d r x V A) (Pay (le_n_S _ _ J))) as Fit.
 pose proof (Nat.Div0.mul_div_le x 2) as Half.
 pose proof (keep_later d r x (x/2) 1 V eq_refl A (later_second k x K X) ltac:(lia)
   Fit (forced_fit _ _ _ A Fit) (second_marks k x K X)) as Ready.
 set (B:=rowBase k U). set (t:=S (m-x)). assert (E:x+t=S m) by (unfold t;lia).
 assert (E1:x+(m-x)=m) by lia.
 destruct (Ready t) as (M & G & Fc & Digit & Land). rewrite E in M,G,Fc,Digit,Land.
 assert (SC:savedCount d r x (x/2) t=wideMarker d r m) by (unfold t;cbn [savedCount];rewrite E1;reflexivity).
 rewrite SC in M,G.
 assert (OutE:secondOut k C U=trailRuns (passGaps d r (S m) (wideMarker d r m)) (rearAfter d r x (x/2) t B)).
 { unfold secondOut. rewrite Toll. reflexivity. }
 set (Q:=rearAfter d r x (x/2) t B) in *.
 assert (I:intact d r (S m) (wideMarker d r m)).
 { pose proof (proj1 (usable d r m V)) as Uh. pose proof (proj2 (usable d r m V)) as Us. exact (proj1 Us). }
 assert (Old:kept d r (S m) (wideMarker d r m) Q [(passGaps d r (S m) (wideMarker d r m),None,None)] Q).
 { split;[exact I|]. cbn [runsZ runsA runsB]. reflexivity. }
 destruct (turn_kept _ _ _ _ _ _ _ V A (second_lined k K) Land Old M G Fc Digit)
   as (Y & pre & T1 & post & Eq & Act & S0 & Out).
 exists post,T1. split.
 - refine (walk_tail (dP d) _ [] _ pre Y post T1 _ Act). rewrite <-Eq,OutE. cbn [runsZ runsA runsB]. reflexivity.
 - unfold secondOut. rewrite Toll. unfold secondTail. rewrite (final_next C L12 Ph). fold d r m x B.
   replace (S (S m-x)) with (S t) by (unfold t;lia). cbn [rearAfter]. fold Q. rewrite E,SC. exact Out.
Qed.
Theorem occupied_three n U c :
 let k:=level n in let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 7<=k -> C mod 4=3 -> mergePrice k C -> (x<=4*4^Z.of_nat (upperP k))%Z -> secondToll k=true -> atRoot n U c ->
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
 pose proof (lin3x05_carry.over_route k u K Fu) as Rt. cbv zeta in Rt. rewrite XE in Rt. specialize (Rt X4).
 pose proof (lin3x05_carry.over_third k u K Fu) as TG.
 pose proof (lin3x05_carry.over_amount k u K Fu) as Amt. cbv zeta in Amt. rewrite XE in Amt.
 pose proof (lin3x05_carry.over_token k u K) as Tok. cbv zeta in Tok. rewrite XE in Tok.
 change (upperP k) with P in Rt,TG,Amt,Tok,At.
 pose proof (proj1 (proj2 Fields)) as Stock. fold d r m in Stock. change (upperP k) with P in Stock.
 apply lin3e558_quiet.read_stock in Stock.
 assert (Row:midRow d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u)).
 { split;[exact Scan|]. split;[exact Stock|].
   pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Scan)))))) as Ou. cbv zeta in Ou.
   fold P in Ou. rewrite LP in Ou. rewrite <-Ou. exact (conj Rt TG). }
 destruct (second_again k C U K F L12 Ph Toll) as (w & Tail & Act2 & Eq2). fold u in Act2.
 change (walks (Pnx P) (rowIn (secondD k) (initialUpper k) u) [] (secondOut k C U) w Tail) in Act2.
 rewrite <-Amt in Act2.
 pose proof (mid_walk d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u) [] (secondOut k C U) w Tail Row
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
