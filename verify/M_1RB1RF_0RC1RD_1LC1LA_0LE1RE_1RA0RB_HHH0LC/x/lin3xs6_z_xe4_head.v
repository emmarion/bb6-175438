(* lin3xs6_z_xe4_head: lin3xe4_head WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xe4_head. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe4_site lin3xe4_stop lin3xs6_z_xe4_stop lin3xe4_law lin3xe4_child lin3xs6_z_xe4_child lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e38_lvl lin3e437_six lin3e504_hist lin3e505_pay lin3e525_tick lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e669_origin lin3e671_law lin3e690_price lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e716_fields lin3e716_iter lin3e720_land lin3e728_guard lin3e729_caller lin3e729_slots lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f01_site lin3f02_site lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f71_body lin3f79_base lin3f80_f54_fee lin3xs6_z_f80_f54_fee lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3i24_top lin3xs6_z_i24_top lin3r_rules lin3v05_band lin3v06_coarse lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_cap lin3v22_second lin3xs6_z_v22_second lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_size lin3w07_pair lin3xs6_z_w07_pair lin3w56_ends lin3w56_size lin3x04_step lin3xs6_z_x04_step lin3x05_carry lin3x05_case lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3xs6_z_x05_guard lin3x05_law lin3x05_one lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3x05_slot lin3x05_slotg lin3x05_stopf lin3xs6_z_x05_stopf lin3z07_cap.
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
From L3 Require Import lin3xe4_head.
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
Section Bottom.
Variable BU : list run -> list run.
Definition bottomLaw k (rb:nat) : Prop :=
 let C:=rootDate k in let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> frontAt 19 P FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx P) F1 y' e' /\ y+P+3<=y'<=y+rb /\
  den (BU U) 0inf=obj (den (secondOut k C U) 0inf).
Local Opaque rearAfter horizonX.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP secondOut.
Theorem head_miss n z mode hh cb rb :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_xe4_stop.childStopM n mode hh cb ->
 rb<=6*P+18 -> bottomLaw k rb -> 12<=C -> C+4<=q ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_xe4_child.childHeadM BU lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (6*P+18) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass Rb Bot L12 Cq3 Toll SE.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_v23_head.child_second_anyF n z true Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_xe4_child.childHeadM. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 set (u:=S C).
 destruct (Pass (BU U) h a t g R Fb Td Pay) as (Eh & e & y & obj & len & Run & Rw & Low & Up & I).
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
 destruct (Bot U y e Y4 Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2). fold C P in Mg21,I2.
 assert (Cq:C<=P0K k) by lia.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Mc Cq Rb. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k C F1 y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 assert (Adj:gapAdj F1 w=0) by reflexivity.
 assert (AF:afterGaps F1 w=F1) by reflexivity.
 rewrite AF in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj F1 w<=limit P+P+2+m/2) by (clear -Y5 Wy Yhi Wm Adj Rb;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu. rewrite Eh in Low,Up.
 split;[exact Eh|].
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy ES Adj W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy ES Wm Adj W4 Rb;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem child_step_sizedM lowa lowb n0 z mode hh rc cb mg3 fr3 fo yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootDate k mod 2=1 -> lin3xs6_z_xe4_child.rootLaw BU n ->
 lin3xe4_law.siteLawM n mode ->
 lin3xs6_z_xe4_child.childHeadM BU lowa lowb n mode hh rc cb mg3 fr3 ->
 lin3xs6_z_v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 fo yhi ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RO RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3xs6_z_v23_chain.rows_yhiR lowa lowb n z hh cb mg3 fr3 fo yhi Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (lin3xs6_z_xe4_child.child_stepM BU lowa lowb n0 z mode hh rc cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RO RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3w56_size.hand_factsR6 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3w56_size.hand_winR6 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
Theorem child_step_genM n0 z mode hh cb rb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true ->
 C mod 2=1 -> lin3xs6_z_xe4_child.rootLaw BU n -> rb<=6*P+18 -> bottomLaw k rb ->
 lin3xe4_law.siteLawM n mode -> lin3xs6_z_xe4_stop.childStopM n mode hh cb -> 12<=C -> C+4<=q ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb.
Proof.
 intros n k q P C v Ek K4 Z1 Zc C0 Hh EP S2 RO RC Rb Bot Law Pass L12 Cq4 St SE Dec Start Nx.
 pose proof (head_miss n z mode hh cb rb Ek C0 Pass Rb Bot L12 Cq4 St SE) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (child_step_sizedM _ _ n0 z mode hh (6*P+18) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RO RC Law
   Head Rows Start Nx).
Qed.
End Bottom.
