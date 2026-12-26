(* lin3xs6_z_ex4_head: lin3ex4_head WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex4_head. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f55_rows lin3xs6_z_f55_rows lin3f79_base lin3f80_f55_rows lin3xs6_z_f80_f55_rows lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3r_rules lin3v18_second lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_root lin3xs6_z_v22_root lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_unpaid lin3xs6_z_v23_unpaid lin3w07_pair lin3xs6_z_w07_pair lin3w37_chain lin3xs6_z_w37_chain lin3w37_stop lin3xs6_z_w37_stop lin3x04_dec lin3xs6_z_x04_dec lin3x04_heads lin3xs6_z_x04_heads lin3x52_root lin3xs6_z_x52_root.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e695_law lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e787_seed lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e705_end.
From L3 Require Import lin3f55_rows lin3xs6_z_f55_rows lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3ex4_head.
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
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Theorem head_lowX n z (TD:tailRel) hh cb fr' :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh cb ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV /\ 0<wideMarker d r2 m) ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass First L12 Cq3 Ph Toll SE.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_v23_head.child_second_anyF n z false Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (seedAt k U) as [[u m0] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m0 base Seed Td Pay) as (Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 unfold seedAt in Seed. cbv zeta in Seed. fold k C in Seed.
 destruct (first_dec k C) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-.
 rewrite <-Eu in Low,Up,Lt,Tq.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F1' C0;unfold Pnx;lia).
 assert (Yhi:y+3*P+12<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 assert (Ph':C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV) by (destruct Ph as [H|(H1 & H2 & _)];[left;exact H|right;exact (conj H1 H2)]).
 destruct (lin3xs6_z_v22_root.root_bottom_front k U 19 fr' y e K7 L12 Ph' ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) Y4 Yhi Rw)
   as (o2 & l2 & e2 & y2 & Path & Mg & Wy & I2).
 fold C P in Mg,Wy,I2.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg) as Mg21.
 assert (Cq:C<=P0K k) by lia.
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k C fr' y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 pose proof (gapAdj_le fr' w) as Adj.
 assert (AF:afterGaps fr' w=FE).
 { destruct Ph as [(_ & ->)|(_ & -> & Wp)];[reflexivity|]. destruct w;[inversion Wp|reflexivity]. }
 rewrite AF in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj fr' w<=limit P+P+2+m/2) by (clear -Y5 Wy Yhi Wm Adj;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu.
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy Adj W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy Wm Adj W4;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem head_seedX n z (TD:tailRel) hh cb gr :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh cb ->
 lin3xs6_z_x04_heads.childRootS n gr -> P+4<=gr<=2*P+7 -> C+4<=q -> 0<wideMarker d r2 m ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass (NF & Rt) Gr Cq3 Wp Toll SE. cbv zeta in NF,Rt. fold k C P in NF,Rt.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_v23_head.child_second_anyF n z false Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (seedAt k U) as [[u m0] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m0 base Seed Td Pay) as (Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 pose proof (lin3x04_heads.seed_date k U NF) as Eu. cbv zeta in Eu. fold C in Eu. rewrite Seed in Eu. cbn [fst] in Eu.
 specialize (Rt U y e). rewrite Seed in Rt. cbn [snd] in Rt.
 rewrite Eu in Low,Up,Lt,Tq.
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
 destruct (Rt Y4 Yhi Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 set (y2:=y+gr) in *. assert (Wy:y2=y+gr) by reflexivity. clearbody y2.
 change (margin 20 (p4 (Pnx P)) KV 0 y2 3 e2) with (frontAt (19+1) (Pnx P) FV y2 e2) in Mg.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg) as Mg21.
 assert (Cq:C<=P0K k) by lia.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Gr Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k C FV y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 assert (Adj:gapAdj FV w=1) by (destruct w;[inversion Wp|reflexivity]).
 assert (AF:afterGaps FV w=FE) by (destruct w;[inversion Wp|reflexivity]).
 rewrite AF in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj FV w<=limit P+P+2+m/2) by (clear -Y5 Wy Gr Yhi Wm Adj;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu.
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy Gr Wp ES Adj W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy Gr ES Wm Adj W4;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem head_seed2X n z (TD:tailRel) hh cb gr :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh cb ->
 lin3xs6_z_x52_root.childRootS2 n gr -> P+4<=gr<=4*P+12 -> C+4<=q ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass (NF & Rt) Gr Cq3 Toll SE. cbv zeta in NF,Rt. fold k C P in NF,Rt.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_v23_head.child_second_anyF n z true Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (seedAt k U) as [[u m0] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m0 base Seed Td Pay) as (Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 pose proof (lin3x04_heads.seed_date k U NF) as Eu. cbv zeta in Eu. fold C in Eu. rewrite Seed in Eu. cbn [fst] in Eu.
 specialize (Rt U y e). rewrite Seed in Rt. cbn [snd] in Rt.
 rewrite Eu in Low,Up,Lt,Tq.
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
 destruct (Rt Y4 Yhi Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 set (y2:=y+gr) in *. assert (Wy:y2=y+gr) by reflexivity. clearbody y2.
 change (margin 20 (p4 (Pnx P)) K1 1 y2 3 e2) with (frontAt (19+1) (Pnx P) F1 y2 e2) in Mg.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg) as Mg21.
 assert (Cq:C<=P0K k) by lia.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Gr Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k C F1 y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 assert (Adj:gapAdj F1 w=0) by (destruct w;reflexivity).
 assert (AF:afterGaps F1 w=F1) by (destruct w;reflexivity).
 rewrite AF,Adj in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-0<=limit P+P+2+m/2) by (clear -Y5 Wy Gr Yhi Wm;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu.
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy Gr ES W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy Gr ES Wm W4;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem child_step_genZX n0 z (TD:tailRel) hh cb fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 lin3w37_stop.siteLawX n TD -> lin3xs6_z_w37_stop.childStopX n TD hh cb ->
 rootFirst k C -> 12<=C -> C+3<=q -> (C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker d r2 m) -> secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 C0 Hh EP S2 RC Law Pass Rfi C12 Cq3 Ph St SE Rows Start Nx.
 assert (Head:lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (3*P+9) cb (21+botMg v)%Z (botFront FE v)).
 { destruct Ph as [Ph|(Ph & Wp)].
   - exact (head_lowX n z TD hh cb FE Ek C0 Pass Rfi C12 Cq3 (or_introl (conj Ph eq_refl)) St SE).
   - exact (head_lowX n z TD hh cb FV Ek C0 Pass Rfi C12 Cq3 (or_intror (conj Ph (conj eq_refl Wp))) St SE). }
 exact (lin3xs6_z_w37_chain.child_step_sizedX _ _ n0 z TD hh (3*P+9) cb _ _ fo ws yhi src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law Head Rows Start Nx).
Qed.
Theorem child_step_genSX n0 z (TD:tailRel) hh cb gr fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 lin3w37_stop.siteLawX n TD -> lin3xs6_z_w37_stop.childStopX n TD hh cb ->
 lin3xs6_z_x04_heads.childRootS n gr -> P+4<=gr<=2*P+7 -> C+4<=q -> 0<wideMarker d r2 m -> secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 C0 Hh EP S2 RC Law Pass Root Gr Cq4 Wp St SE Rows Start Nx.
 pose proof (head_seedX n z TD hh cb gr Ek C0 Pass Root Gr Cq4 Wp St SE) as Head.
 exact (lin3xs6_z_w37_chain.child_step_sizedX _ _ n0 z TD hh (3*P+9) cb _ _ fo ws yhi src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law Head Rows Start Nx).
Qed.
Theorem child_step_genS2X n0 z (TD:tailRel) hh cb gr fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 lin3w37_stop.siteLawX n TD -> lin3xs6_z_w37_stop.childStopX n TD hh cb ->
 lin3xs6_z_x52_root.childRootS2 n gr -> P+4<=gr<=4*P+12 -> C+4<=q -> secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 C0 Hh EP S2 RC Law Pass Root Gr Cq4 St SE Rows Start Nx.
 pose proof (head_seed2X n z TD hh cb gr Ek C0 Pass Root Gr Cq4 St SE) as Head.
 exact (lin3xs6_z_w37_chain.child_step_sizedX _ _ n0 z TD hh (3*P+9) cb _ _ fo ws yhi src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law Head Rows Start Nx).
Qed.
Local Notation rowFrontU := lin3f27_link.rowFront.
Theorem second_lowX n (TD:tailRel) hh rc c0 U h a t g R Fb lo hi :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 7<=k -> 33<=c0<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh c0 -> childRootH n rc c0 ->
 secondToll k=false -> x mod 2=0 ->
 lin3xs6_z_f55_rows.rowGuard2 21 d r2 (S x) (S m) v lin3f27_link.F1 lo hi ->
 lo<=4*P+45 -> limit P+P+2<=hi ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  frontAt (21+botMg v) (Pnx (Pnx P)) (rowFrontU d r2 (S x) (S m) v lin3f27_link.F1) y e /\
  baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc+rowGrow d r2 (S x) (S m) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
Proof.
 intros m' k q C P d r2 m x v K7 C0 Pass Root Toll Ev G Lo Hi TDu Pay.
 destruct (lin3xs6_z_w37_chain.child_bottomX n TD hh rc c0 U h a t g R Fb K7 C0 Pass Root TDu Pay)
   as (Lt & e & y & obj & len & Run & Mg & ((Ylo & Yhi) & Yc & Yu) & I).
 fold m' k q C P in Run,Mg,Ylo,Yhi,I,Lt.
 rewrite (lin3v18_second.second_low_even k C U Toll Ev) in I. fold d r2 x m v in I.
 destruct (lin3xs6_z_f80_f55_rows.row_link2 21 d r2 (S x) (S m) v lin3f27_link.F1 lo hi y e G ltac:(clear -Ylo Yhi Lo Hi;lia) Mg)
   as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists e1,y1. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run1)|]. split;[exact M1|].
 split;[fold k P in Yc,Yu;clear -Yc Yu W1;lia|].
 rewrite I,D1. reflexivity.
Qed.
Theorem head_unpaidX n (TD:tailRel) hh rc cb lo hi :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 7<=k -> 33<=cb<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh cb -> childRootH n rc cb ->
 secondToll k=false -> x mod 2=0 -> x<m ->
 lin3xs6_z_f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 lo hi -> lo<=4*P+45 -> limit P+P+2<=hi ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n TD hh rc cb (21+botMg v)%Z (rowFrontU d r2 (S x) (S m) v F1).
Proof.
 intros k q C P d r2 m x v K7 C0 Pass Root St Ev Xm G Lo Hi.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 pose proof (proj1 (proj2 Root)) as Rc. cbv zeta in Rc. fold k P in Rc.
 destruct (lin3xs6_z_w37_chain.child_bottomX n TD hh rc cb U h a t g R Fb K7 C0 Pass Root Td Pay) as (Lt & _).
 fold k q C in Lt.
 destruct (second_lowX n TD hh rc cb U h a t g R Fb lo hi K7 C0 Pass Root St Ev G Lo Hi Td Pay)
   as (e & y & obj & len & Run & M & (Yl & Yu) & I).
 fold k q C P d r2 m x v in M,Yl,Yu,I.
 pose proof (lin3v23_unpaid.base_limit n hh cb K7 Lt (proj2 C0)) as BL. cbv zeta in BL. fold k P in BL.
 pose proof (lin3v23_unpaid.low_grow k C K7 Xm) as LG. cbv zeta in LG. fold d r2 m x P in LG.
 exists e,y,obj,len.
 split;[exact Run|]. split;[pose proof (botMg_bound v);unfold rOK;lia|]. split;[exact M|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_unpaid.lowaU,lin3v23_unpaid.lowbU. cbv zeta. fold k P.
   split;[apply Nat.max_lub;[lia|clear -Yl Rc;lia]|clear -Yu BL LG Rc;lia]. }
 split;[clear -Yu LG;lia|exact I].
Qed.
Theorem child_step_genUX n0 z (TD:tailRel) hh rc cb fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let v:=lin3v18_second.spentFields k in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3w37_stop.siteLawX n TD -> lin3xs6_z_w37_stop.childStopX n TD hh cb -> childRootH n rc cb -> lin3x04_dec.lowDec k ->
 lin3xs6_z_w37_chain.childRowsW lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh cb (21+botMg v)%Z F1 fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh rc cb.
Proof.
 intros n k q P v Ek K4 Z1 C0 Hh EP S2 RC Law Pass Root Ld Rows Start Nx.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_x04_dec.low_guard_dec n z Ek Ld) as (G & Fr). fold k P in G,Fr.
 destruct Ld as (X4 & Toll & T4 & _).
 assert (Ev:horizonX k mod 2=0).
 { pose proof (Nat.div_mod (horizonX k) 4 ltac:(lia)). pose proof (Nat.div_mod (horizonX k) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (horizonX k) 2 ltac:(lia)). lia. }
 assert (Xm:horizonX k<finalCall (lin3e671_law.rootDate k)) by (clear -T4;lia).
 pose proof (head_unpaidX n TD hh rc cb _ _ K7 C0 Pass Root Toll Ev Xm G (le_n _) (le_n _)) as Head. cbv zeta in Head. fold k in Head. rewrite Fr in Head.
 assert (Rc:rc<=3*upperP k+9).
 { pose proof (proj2 (proj1 (proj2 Root))) as Rc. cbv zeta in Rc. change (rc<=3*upperP k+7) in Rc. clear -Rc. lia. }
 exact (lin3xs6_z_w37_chain.child_step_sizedX _ _ n0 z TD hh rc cb _ _ fo ws yhi src Ek K4 Z1 (proj2 C0) Rc Hh EP S2 RC Law Head Rows Start Nx).
Qed.
