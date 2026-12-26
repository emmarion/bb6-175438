(* lin3xs6_z_ex4_ohead: lin3ex4_ohead WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex4_ohead. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e705_end lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e729_caller lin3e786_switch lin3e93_sweep lin3ex4_ostop lin3xs6_z_ex4_ostop lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3i06_rear lin3xs6_z_i06_rear lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_rows lin3xs6_z_v23_rows lin3w07_pair lin3xs6_z_w07_pair lin3w37_chain lin3xs6_z_w37_chain lin3w56_head lin3xs6_z_w56_head lin3x05_guard lin3xs6_z_x05_guard lin3x05_site lin3x05_slot lin3x05_word lin3xs6_z_x05_word.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w56_head lin3xs6_z_w56_head.
From L3 Require Import lin3ex4_ohead.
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
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Local Notation occRear := lin3x05_site.occRear.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Theorem head_occX n z (TD:tailRel) hh cb :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_ex4_ostop.childStopOX n TD hh cb ->
 C mod 4=1 -> 12<=C -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z -> C+4<=q ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass Mo L12 X4 Cq3 Toll SE.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_v23_head.child_second_anyF n z true Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 set (u:=S C).
 destruct (Pass U h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I. fold C u in Low,Up.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by (unfold u;lia).
 unfold u in Low,Up,Tq.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F1' C0;unfold Pnx;lia).
 assert (Yhi:y+3*P+12<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 destruct (lin3xs6_z_x05_word.occ_bottom k U y e K7 L12 Mo X4 Y4 Yhi Rw) as (o2 & l2 & e2 & Path & Mg21 & I2). fold C P in Mg21,I2.
 set (y2:=y+2*P+6) in *. assert (Wy:y2=y+2*P+6) by reflexivity. clearbody y2.
 change (margin 21 (p4 (Pnx P)) K1 1 y2 3 e2) with (frontAt 21 (Pnx P) F1 y2 e2) in Mg21.
 assert (Cq:C<=P0K k) by lia.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k C F1 y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 assert (Adj:gapAdj F1 w=0) by reflexivity.
 assert (AF:afterGaps F1 w=F1) by reflexivity.
 rewrite AF in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj F1 w<=limit P+P+2+m/2) by (clear -Y5 Wy Yhi Wm Adj;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu.
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy ES Adj W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy ES Wm Adj W4;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem head_occ3X n z (TD:tailRel) hh cb :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_ex4_ostop.childStopOX n TD hh cb ->
 C mod 4=3 -> 12<=C -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z -> C+4<=q ->
 secondToll k=true -> secondEndsX n ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (6*P+18) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 x v Kz C0 Pass Mo L12 X4 Cq3 Toll SE.
 assert (K7:7<=k) by lia.
 destruct (child_second_anyX n z Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 x v in R3,Sec.
 set (m:=finalCall C).
 assert (Em:finalCall (S C)=S m) by exact (lin3x05_slot.final_next C L12 Mo).
 rewrite Em in Sec.
 destruct (lin3e668_law.final_bounds k C K7 (lin3e671_law.root_date k K7)) as [XM _]. cbv zeta in XM. fold x C m in XM.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 x v. fold m.
 intros U h a t g R Fb Td Pay.
 set (u:=S C).
 destruct (Pass U h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I. fold C u in Low,Up.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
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
 subst uu.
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
