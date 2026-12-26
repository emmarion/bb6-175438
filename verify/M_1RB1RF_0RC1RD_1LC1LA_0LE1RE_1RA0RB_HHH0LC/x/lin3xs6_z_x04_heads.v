(* lin3xs6_z_x04_heads: lin3x04_heads WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_heads. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e705_end lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e720_land lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3e787_stop lin3e93_sweep lin3f01_guard lin3f01_site lin3f03_guard lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3r_rules lin3v04_band lin3v15_empty lin3xs6_z_v15_empty lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w07_pair lin3xs6_z_w07_pair lin3x04_root lin3xs6_z_x04_root lin3x04_site lin3x04_step lin3xs6_z_x04_step lin3x04_stop lin3xs6_z_x04_stop.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e696_last lin3e695_law lin3e671_law lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e786_switch lin3e720_land lin3e93_sweep.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f03_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e787_seed lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3e696_last lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_site.
From L3 Require Import lin3x04_heads.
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
Local Notation FV := lin3f27_link.FV.
Definition childRootS n gr : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 ~rootFirst k C /\
 forall U y e,
  Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) KV 0 (y+gr) 3 e' /\
   den (snd (seedAt k U)) 0inf=obj (den (secondOut k C U) 0inf).
Theorem child_root_empty n :
 let k:=level n in let C:=lin3e671_law.rootDate k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=0 -> childRootS n (upperP k+4).
Proof.
 intros k C K E L12 M. destruct (lin3v15_empty.empty_not_first k C K E) as (NF & NU).
 split;[exact NF|]. fold k C. intros U y e Y Lim A.
 destruct (lin3xs6_z_x04_root.empty_bottom k y e K E L12 M Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[replace (y+(upperP k+4)) with (y+upperP k+4) by lia;exact Mg|].
 refine (eq_trans _ (D (secondOut k C U))). unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|_];[contradiction|].
 unfold lin3v15_empty.emptySlot. cbv zeta. fold C.
 destruct (slots k C) as [[[? ?] ?] ?]. reflexivity.
Qed.
Theorem child_root_extra n :
 let k:=level n in let C:=lin3e671_law.rootDate k in
 7<=k -> ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=1 -> childRootS n (2*upperP k+7).
Proof.
 intros k C K NF Fu L12 M.
 split;[exact NF|]. fold k C. intros U y e Y Lim A.
 destruct (lin3xs6_z_x04_root.extra_bottom k U y e K NF Fu L12 M Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[replace (y+(2*upperP k+7)) with (y+2*upperP k+7) by lia;exact Mg|].
 refine (eq_trans _ D). unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|X];[reflexivity|contradiction].
Qed.
Local Opaque lin3e716_iter.rearAfter horizonX.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
Theorem head_seed n z mode hh cb gr :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> childStopH n mode hh cb ->
 childRootS n gr -> P+4<=gr<=2*P+7 -> C+4<=q -> 0<wideMarker d r2 m ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass (NF & Rt) Gr Cq3 Wp Toll SE. cbv zeta in NF,Rt. fold k C P in NF,Rt.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_v23_head.child_second_anyF n z false Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_v23_chain.childHead. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (seedAt k U) as [[u m0] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m0 base Seed Td Pay) as (Eh & Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft (S n) h) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 pose proof (seed_date k U NF) as Eu. cbv zeta in Eu. fold C in Eu. rewrite Seed in Eu. cbn [fst] in Eu.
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
 subst uu. rewrite Eh in Low,Up.
 split;[exact Eh|].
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
Theorem child_step_genS n0 z mode hh cb gr (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 siteLaw n mode -> childStopH n mode hh cb -> childRootS n gr -> P+4<=gr<=2*P+7 -> C+4<=q ->
 0<wideMarker d r2 m -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Root Gr Cq4 Wp St SE Dec Start Nx.
 pose proof (head_seed n z mode hh cb gr Ek C0 Pass Root Gr Cq4 Wp St SE) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (lin3xs6_z_x04_step.child_step_sizedL _ _ n0 z mode hh (3*P+9) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem child_step_merge_empty n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true ->
 lin3v04_band.fullBand k q ->
 lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=0 -> C+4<=q -> 0<wideMarker d r2 m -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 B Em L12 CM Cq4 Wp St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (RC:rootCase k C) by (right;right;exact Em).
 pose proof (proj1 (lin3v15_empty.empty_not_first k C K7 Em)) as NF.
 assert (Sg:seedGap k) by (intro X;contradiction).
 assert (C0:33<=3*PK k+8<=4*PK k+9) by lia.
 assert (Hh:8*q+36<=2*(20+4*q)<=8*q+42) by lia.
 assert (Gr:P+4<=P+4<=2*P+7) by (clearbody P;clear;lia).
 pose proof (site_law_merge n K7 K4 B) as Law.
 exact (child_step_genS n0 z MergeTwo (20+4*q) (3*PK k+8) (P+4) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (lin3xs6_z_x04_stop.child_stop_merge n z Ek K4 B RC Sg) (child_root_empty n K7 Em L12 CM) Gr Cq4 Wp St SE Dec Start Nx).
Qed.
Theorem child_step_four_extra n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=1 -> C+4<=q -> 0<wideMarker d r2 m -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 Cs Ta NF Fu L12 CM Cq4 Wp St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (RC:rootCase k C) by (right;left;exact Fu).
 assert (Sg:seedGap k) by (intro X;contradiction).
 assert (C0:33<=4*PK k+9<=4*PK k+9) by lia.
 assert (Hh:8*q+36<=2*(21+4*q)<=8*q+42) by lia.
 assert (Gr:P+4<=2*P+7<=2*P+7) by (clearbody P;clear;lia).
 assert (Tg:lin3f01_site.tailGuard n q CrossFour).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossFour Ta)). }
 pose proof (site_law_guard n CrossFour K7 K4 Cs Tg) as Law.
 exact (child_step_genS n0 z CrossFour (21+4*q) (4*PK k+9) (2*P+7) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (child_stop_fourH n K7 K4 Cs Ta RC Sg) (child_root_extra n K7 NF Fu L12 CM) Gr Cq4 Wp St SE Dec Start Nx).
Qed.
