(* lin3xs6_z_w56_head: lin3w56_head WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w56_head. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e38_lvl lin3e437_six lin3e504_hist lin3e505_pay lin3e525_tick lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e669_origin lin3e671_law lin3e690_price lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e716_fields lin3e716_iter lin3e720_land lin3e728_guard lin3e729_caller lin3e729_slots lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f01_site lin3f02_site lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f71_body lin3f79_base lin3f80_f54_fee lin3xs6_z_f80_f54_fee lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3i24_top lin3xs6_z_i24_top lin3r_rules lin3v05_band lin3v06_coarse lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_cap lin3v22_second lin3xs6_z_v22_second lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_size lin3w07_pair lin3xs6_z_w07_pair lin3w56_ends lin3w56_size lin3x04_step lin3xs6_z_x04_step lin3x05_carry lin3x05_case lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3xs6_z_x05_guard lin3x05_law lin3x05_one lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3x05_slot lin3x05_slotg lin3x05_stopf lin3xs6_z_x05_stopf lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e525_tick lin3e659_bound lin3e669_origin lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e259_index lin3e716_fields.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e671_law lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e668_law lin3e786_switch lin3e720_land lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e729_slots lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_site lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e728_guard lin3e729_slots lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f31_ten lin3xs6_z_f31_ten lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end.
From L3 Require Import lin3f54_fee lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3f27_fold lin3e653_start.
From L3 Require Import lin3f71_body lin3f02_site lin3f27_link lin3xs6_z_f27_link lin3f54_fee lin3f31_ten lin3xs6_z_f31_ten lin3i24_top lin3xs6_z_i24_top lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w56_head.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Theorem occ_bottom3 k U mg y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+2) ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+3*P+12<=limit P -> frontAt mg P FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt (mg+1) (Pnx P) FE y' e' /\ y<=y'<=y+3*P+9 /\
  den (lin3x05_one.occBottom k U) 0inf=obj (den (secondOut k (S C) U) 0inf).
Proof.
 intros C P K L12 M X R0 R2 Q Lim A. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=4*4^Z.of_nat (upperP k))%Z).
 { unfold lin3e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 destruct (lin3x05_slotg.slot_three k C K F L12 M XE) as [Bg _].
 pose proof (lin3x05_carry.slots_next k C L12 M) as Es. cbv zeta in Es.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (G:lin3f54_fee.botGuard2 P FE (lin3e720_land.slots k (S C))).
 { rewrite Es in Bg |- *. exact (proj1 Bg). }
 assert (Rm:lin3f31_ten.botRoom P (lin3e720_land.slots k (S C)) (y-Z.to_nat (mg-536870912))) by (rewrite Es;apply (Nat.le_trans _ (Pnx P+36));[exact (Nat.le_refl _)|clear -Q;lia]).
 destruct (lin3xs6_z_f80_f54_fee.bottom_link2 mg P FE (lin3e720_land.slots k (S C)) y e R0 R2 ltac:(lia) G Rm Lim A)
   as (obj & len & e' & y' & Run & End & W & Dn).
 rewrite Es in End,W. cbn [lin3f27_link.botMg lin3f27_link.botFront lin3f31_ten.botLow] in End,W.
 exists obj,len,e',y'. split;[exact Run|]. split;[exact End|]. split;[clear -W;lia|].
 rewrite <-(Dn (secondOut k (S C) U)). unfold lin3x05_one.occBottom. fold C. rewrite Es.
 unfold lin3e716_fields.originalRear,lin3e729_slots.slotRuns. reflexivity.
Qed.
Definition childSecondX n mg3 fr3 : Prop :=
 let k:=level n in
 let C:=S (lin3e671_law.rootDate k) in let P:=upperP k in let P2:=Pnx P in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in let v:=returnFields d r2 x in
 let lo:=4*P+45 in let hi:=limit P+P+2+m/2 in
 rOK mg3 /\
 forall q s,lo<=q<=hi -> lin3xs6_z_f17_row.rowAt 21 P2 false q 3 s ->
  exists obj len e q',lin3f79_base.StepOKL s obj len e /\
   frontAt mg3 (Pnx P2) fr3 q' e /\
   q+T*(P2+3)<=q'<=q+T*(P2+3)+x/2+3*P2+10 /\
   forall Tt,den (rearAfter d r2 x (x/2) T (slotRuns P2 v Tt)) 0inf=obj (den Tt 0inf).
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_second_anyX n z :
 let k:=level n in
 let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> secondEndsX n -> childSecondX n (21+botMg v)%Z (botFront lin3f27_link.FE v).
Proof.
 intros k P d r2 x v Kz (T5 & EF).
 set (C0:=lin3e671_law.rootDate k). set (C:=S C0).
 set (m:=finalCall C). set (T:=S (m-x)).
 assert (K:7<=k) by lia.
 destruct (lin3e668_law.final_bounds k C0 K (lin3e671_law.root_date k K)) as [XF0 _]. cbv zeta in XF0. fold x C0 in XF0.
 pose proof (lin3x05_pass.final_le C0) as FL. fold C m in FL.
 assert (XF:x<=m) by lia.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C0 in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m<=P) by (unfold C in C12;clear -C12 CH HF EP;lia).
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 fold k C0 C m x in T5. fold T in T5.
 destruct (lin3f71_body.body_rooms P T (x/2) (m/2) T5 ltac:(unfold T;clear -XF MP C12 CH HF EP;lia) ltac:(clear -XF MP X2';lia) ltac:(clear -MP M2';lia)) as (A & B & E).
 fold k C0 C in EF.
 pose proof (lin3w56_ends.two_ends_at k C K XF EF) as Gd.
 destruct (Nat.eq_dec (x mod 4) 0) as [D|D].
 - destruct (lin3xs6_z_w07_pair.second_pair_guard k C _ _ K Gd D A B E) as (nn & y & g & Ev & Bg).
   fold d r2 x in Ev. unfold v. rewrite Ev.
   unfold childSecondX. cbv zeta. fold k C0 C P d r2 x m. rewrite Ev.
   change (21+botMg (nn,sixGap (Pnx P),Some y,Some g))%Z with (21+2)%Z.
   change (botFront lin3f27_link.FE (nn,sixGap (Pnx P),Some y,Some g)) with lin3f27_link.F1.
   split;[unfold rOK;lia|].
   intros q s Q M.
   destruct (lin3xs6_z_w07_pair.body_link_pair 21 d r2 x (m-x) nn y g false _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
 - pose proof (lin3xs6_z_v22_second.second_body_guard_any k C _ _ K Gd D A B E) as Bg.
   unfold childSecondX. cbv zeta. fold k C0 C P d r2 x m v.
   split;[pose proof (botMg_bound v);unfold rOK;lia|].
   intros q s Q M.
   destruct (body_link2 21 d r2 x (m-x) v false _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
Qed.
Local Opaque rearAfter horizonX.
Local Transparent secondOut.
Theorem head_occ3 n z mode hh cb :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_x05_child.childStopO n mode hh cb ->
 C mod 4=3 -> 12<=C -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z -> C+4<=q ->
 secondToll k=true -> secondEndsX n ->
 lin3xs6_z_x05_child.childHeadO lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (6*P+18) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 x v Kz C0 Pass Mo L12 X4 Cq3 Toll SE.
 assert (K7:7<=k) by lia.
 destruct (child_second_anyX n z Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 x v in R3,Sec.
 set (m:=finalCall C).
 assert (Em:finalCall (S C)=S m) by exact (lin3x05_slot.final_next C L12 Mo).
 rewrite Em in Sec.
 destruct (lin3e668_law.final_bounds k C K7 (lin3e671_law.root_date k K7)) as [XM _]. cbv zeta in XM. fold x C m in XM.
 unfold lin3xs6_z_x05_child.childHeadO. cbv zeta. fold k q C P d r2 x v. fold m.
 intros U h a t g R Fb Td Pay.
 set (u:=S C).
 destruct (Pass U h a t g R Fb Td Pay) as (Eh & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I. fold C u in Low,Up.
 set (uu:=turnsLeft (S n) h) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by (unfold u;lia).
 unfold u in Low,Up,Tq.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F1' C0;unfold Pnx;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 assert (Yhi3:y+3*P+12<=limit P) by lia.
 destruct (occ_bottom3 k U 19 y e K7 L12 Mo X4 ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) Y4 Yhi3 Rw)
   as (o2 & l2 & e2 & y2 & Path & Mg & Wy & I2).
 fold C P in Mg,Wy,I2.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg) as Mg21.
 assert (Cq:S C<=P0K k) by lia.
 assert (Mc:S m<=S C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+finalCall (S C)<=limit (Pnx P)).
 { rewrite Em. clear -Yhi Wy Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k (S C) FE y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 rewrite Em in Mg3,Wm,I3.
 fold d r2 x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 (S m)) in *.
 pose proof (gapAdj_le FE w) as Adj.
 assert (AF:afterGaps FE w=FE) by reflexivity.
 rewrite AF in Mg3.
 assert (M2:S m/2<=m/2+1).
 { pose proof (Nat.div_mod_eq (S m) 2). pose proof (Nat.div_mod_eq m 2).
   pose proof (Nat.mod_upper_bound (S m) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. }
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj FE w<=limit P+P+2+S m/2) by (clear -Y5 Wy Yhi Wm Adj M2;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 assert (EW:S (S m-x)*(Pnx P+3)=S (m-x)*(Pnx P+3)+(Pnx P+3)).
 { replace (S (S m-x)) with (S (S (m-x))) by lia. ring. }
 rewrite EW in W4.
 subst uu. rewrite Eh in Low,Up.
 split;[exact Eh|].
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 assert (PP:Pnx P=4*P+8) by (unfold Pnx;lia).
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy ES Adj W4 PP;lia]|clear -Y3 W4 Yhi Wy Wm Adj M2 PP;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy ES Wm Adj W4 M2 PP;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem child_step_sized6 lowa lowb n0 z mode hh rc cb mg3 fr3 fo yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3x05_site.occCase k ->
 lin3x05_child.siteLawO n mode ->
 lin3xs6_z_x05_child.childHeadO lowa lowb n mode hh rc cb mg3 fr3 ->
 lin3xs6_z_v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 fo yhi ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3xs6_z_v23_chain.rows_yhiR lowa lowb n z hh cb mg3 fr3 fo yhi Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (lin3xs6_z_x05_child.child_stepO lowa lowb n0 z mode hh rc cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3w56_size.hand_factsR6 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3w56_size.hand_winR6 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
Theorem child_step_genO3 n0 z mode hh cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3x05_site.occCase k ->
 lin3x05_child.siteLawO n mode -> lin3xs6_z_x05_child.childStopO n mode hh cb -> C mod 4=3 -> 12<=C -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z -> C+4<=q ->
 secondToll k=true -> secondEndsX n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb.
Proof.
 intros n k q P C v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Mo L12 X4 Cq4 St SE Dec Start Nx.
 pose proof (head_occ3 n z mode hh cb Ek C0 Pass Mo L12 X4 Cq4 St SE) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (child_step_sized6 _ _ n0 z mode hh (6*P+18) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem occ_step_four3 n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 C mod 4=3 -> 12<=C -> lin3x05_case.lowBand k -> lin3x05_child.occGap k -> 0<wideMarker (lowD k 3) (due k 0) q -> C+4<=q -> secondToll k=true ->
 secondEndsX n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (6*P+18) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (6*P+18) (4*PK k+9).
Proof.
 intros n k q P C d r2 v Ek K4 Z1 Zc EP S2 Cs Ta Mo L12 LB Gap Lm Cq4 St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 destruct (lin3x05_case.case_three_low k K7 Mo LB St) as (RC & X4). pose proof (proj1 LB) as Odd. pose proof (lin3x05_guard.case_cap k K7 RC) as XA.
 assert (C0:33<=4*PK k+9<=4*PK k+9) by lia.
 assert (Hh:8*q+36<=2*(21+4*q)<=8*q+42) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossFour).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossFour Ta)). }
 pose proof (lin3x05_law.occ_law_guard n CrossFour K7 K4 Cs Tg) as Law.
 exact (child_step_genO3 n0 z CrossFour (21+4*q) (4*PK k+9) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (lin3xs6_z_x05_stopf.occ_stop_four n K7 K4 Cs Ta Lm Odd XA Gap) Mo L12 X4 Cq4 St SE Dec Start Nx).
Qed.
