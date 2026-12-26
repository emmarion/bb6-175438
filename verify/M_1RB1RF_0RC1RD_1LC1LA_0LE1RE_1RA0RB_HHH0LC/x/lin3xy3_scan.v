From L3 Require lin3e103_asc lin3e11_inv lin3e15_ucls lin3e223_place lin3e257_budget lin3e257_gate lin3e257_measured lin3e259_index lin3e288_reserve lin3e323_land lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e530_ledger lin3e544_head lin3e570_row lin3e573_order lin3e577_tick lin3e594_prefix lin3e664_solid lin3e669_align lin3e672_lean lin3e772_bounds lin3e8_arith lin3e9_inv lin3e9_unit lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h68_root lin3h70_root lin3h90_root lin3v09_scan lin3v12_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr.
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
From L3 Require Import lin3e288_reserve lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap save.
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
From L3 Require Import lin3e257_budget.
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
From L3 Require Import lin3e42_fast.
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
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e323_land lin3e257_measured lin3e259_index lin3e530_ledger lin3e594_prefix lin3e544_head.
Local Open Scope nat_scope.
Local Transparent rootShape rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e664_solid lin3e9_unit lin3e15_ucls lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
From L3 Require Import lin3e669_align lin3e34_tr.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due upperP rootLen passGaps lin3e661_place.installed.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e577_tick.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent present.
From L3 Require Import lin3e103_asc lin3e15_ucls lin3e9_inv lin3e8_arith lin3e11_inv.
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
From L3 Require Import lin3e323_land lin3e594_prefix lin3e664_solid lin3e669_align lin3e544_head lin3e525_tick lin3e577_tick lin3e772_bounds lin3e8_arith lin3e34_tr lin3e672_lean lin3e15_ucls lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index lin3e573_order lin3v09_scan.
Import ListNotations.
Local Open Scope nat_scope.
Local Transparent lowD valueAt rootShape lin3e558_idle.rootStock.
Local Transparent walks.
From L3 Require Import lin3v09_scan lin3e288_reserve lin3e772_bounds lin3v12_slot.
Local Open Scope nat_scope.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Opaque lin3h15_e504_hist.due.
From L3 Require lin3x08_tick lin3w43_scan lin3e773_lower lin3e772_index.
Import lin3x08_tick.
(* lin3xy3_scan (stage lin3xy3; written by work/lin3xy3/gen.py from lin3xt1_lscan): THE CONTACT VISIT OF AN OCCUPIED ROOT ABOVE AND BETWEEN THE BANDS, ROUTE FREE (b = the origin flag, true: the line).
   short_scanL : C odd, price x of marker (C+1)/2 at most AP: the scan every such visit starts from (twin of lin3exk_root.short_scan);
   midL, mid_scanL, mid_walk : the ordinary merge visit when the digits of x say so (mergesAt; twin of lin3x05_three.root_mid with lin3ya6_mid.mid_merge);
   mid_band    : 112 X < 15 A, A < 8 X + 3 P + 12 gives midL on the line.   No level, no step bound. *)
From L3 Require lin3v12_mid lin3ya6_mid lin3xd0_row lin3x05_good lin3yb1_mnum lin3e774_residue lin3e774_land.
Definition capL (b:lin3h15_base.Line) k C := C mod 2=1 /\ (valueAt (lowD k 3) (dueL b k 0) C (markerAt 2 C)<=AP (upperP k))%Z.
Definition midL (b:lin3h15_base.Line) k C := lin3v12_mid.mergesAt (lowD k 3) (valueAt (lowD k 3) (dueL b k 0) C (markerAt 2 C)) /\ capL b k C.
Theorem short_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> capL b k C ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F [Odd Cp].
 destruct (lin3h70_root.bottom_readyL b k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (lin3h70_root.bottom_ageL b k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact Cp.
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
     exact (bottom_landL b k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_landL b k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. pose proof (Now m (le_n _)) as Xm. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold x in Xm. lia.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
Theorem mid_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> midL b k C ->
 lin3v12_mid.midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Mg & Cp). destruct (short_scanL b k C K F Cp) as ((D & Reg & Gap & T & X0) & LP & RL & New). fold d r m P a rs in D,Reg,Gap,T,X0,LP,RL,New.
 split;[|exact (conj LP (conj RL New))]. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact T|]. split;[exact X0|]. fold P. rewrite LP. split;[exact Mg|].
 unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
Qed.
Theorem mid_walk b k C G a z R :
 let P:=upperP k in let m:=markerAt 2 C in
 let v:=(m,sixGap P,Some (hold P G a),@None N) in
 7<=k -> firstOverL b k C -> midL b k C -> rich P G -> (0<=a)%Z -> (4100<=hold P G a)%N ->
 walks P (dueL b k C) (@lin3h15_e505_step.line b k C v z) R (@lin3h15_e505_step.line b k (S C) (@lin3h15_e505_step.advance b k C v) z) R /\
 intact (lowD k 3) (dueL b k 0) (S C) m.
Proof.
 intros P m v K F Price Rich Pos Hg.
 set (d:=lowD k 3). set (r:=dueL b k 0).
 destruct (mid_scanL b k C K F Price) as (Scan & LP & RL & New). fold d r m in Scan,LP,RL,New.
 change (dP d) with P in Scan,LP,RL.
 split;[|exact New].
 destruct (lin3h70_root.bottom_readyL b k K) as [V _]. fold d r in V.
 assert (MC:m<=C) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);pose proof (proj1 (proj2 Price)) as O;
   pose proof (Nat.div_mod C 2 ltac:(lia));lia).
 pose proof (floor_value d r C m V MC) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 change (dP d) with P in Reg,HOG,HKU.
 pose proof (proj2 (proj2 Price)) as XA. change (upperP k) with P in XA. fold d r m in XA.
 pose proof (large_any P (valueAt d r C m) G a (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (C0:0<C) by (pose proof (Nat.div_mod C 2 ltac:(lia));pose proof (proj1 (proj2 Price));lia).
 assert (W1:@lin3h15_e504_class.writes b k C m=saved d r C m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (W2:@lin3h15_e504_class.writes b k (S C) m=saved d r (S C) m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (CX:rowIn d r C=dueL b k C) by (apply lin3h70_root.bottom_cashL;lia).
 assert (XE:lin3e257_gate.outR d (dueL b k C) m=valueAt d r C m) by (rewrite <-CX;reflexivity).
 unfold lin3h15_e505_step.line,lin3h15_e505_step.advance,localNext,v,lin3h15_e505_step.frame. cbv zeta.
 fold d. change (dP d) with P. rewrite XE,W1,W2,<-CX,<-RL,<-LP.
 refine (lin3ya6_mid.mid_merge d (rowIn d r C) (saved d r C m) (hold P G a) z R Scan Hg _ _);change (dP d) with P;rewrite LP.
 - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   assert (0<=valueAt d r C m)%Z by lia. nia.
 - exact Room.
Qed.
Theorem mid_band k C : 7<=k -> firstOverL true k C -> C mod 2=1 -> lin3e774_residue.middle (upperP k) (lin3yb1_mnum.lx k C) -> midL true k C.
Proof.
 intros K F Odd M. assert (C1:1<=C) by (pose proof (Nat.div_mod_eq C 2);lia). destruct (lin3h70_root.bottom_readyL true k K) as [V _]. pose proof V as (Lv & Reg & _).
 pose proof (lin3x05_good.first_good k (lin3yb1_mnum.lx k C) ltac:(lia) (lin3yb1_mnum.lx_res k C K F C1) M) as Gd.
 split;[exact (lin3v12_mid.middle_at (lowD k 3) (lin3yb1_mnum.lx k C) Lv Reg M Gd)|]. split;[exact Odd|]. change (lin3yb1_mnum.lx k C<=AP (upperP k))%Z.
 destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). pose proof (lin3e38_sz.AP_R _ Rg) as AE. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (lin3e38_sz.A_big _ Rg) as Bg. pose proof (lin3e38_sz.n_A _ Rg) as NA.
 destruct M as (_ & Hi). unfold lin3e772_index.chargeAt,lin3e774_residue.scale in Hi. lia.
Qed.
