(* lin3xs6_z_w41_head: lin3w41_head WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w41_head. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e37_lean lin3e38_lvl lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e705_end lin3e705_gate lin3e706_join lin3e706_single lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e729_caller lin3e730_pass lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3e93_sweep lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3f80_f24_pass lin3xs6_z_f80_f24_pass lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3r_rules lin3v17_child lin3xs6_z_v17_child lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w07_pair lin3xs6_z_w07_pair lin3w37_chain lin3xs6_z_w37_chain lin3w37_stop lin3xs6_z_w37_stop lin3w41_band lin3w41_root lin3xs6_z_w41_root lin3w41_stop lin3xs6_z_w41_stop lin3x04_heads lin3xs6_z_x04_heads lin3x04_step lin3xs6_z_x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e696_last lin3e695_law lin3e671_law lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e730_pass lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e730_pass lin3e786_switch lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e787_seed lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3e696_last lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e730_pass lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e137_cnt lin3e705_end lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v17_child lin3xs6_z_v17_child lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild.
From L3 Require Import lin3w41_head.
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
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Definition childRootF n rc : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 ~rootFirst k C /\ 2*P+6<=rc<=3*P+7 /\ C+4<=q /\
 forall U y e,
  Pnx P+36<=y -> y+4*P+16<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+rc+(P+3)) 3 e' /\
   den (snd (seedAt k U)) 0inf=obj (den (secondOut k C U) 0inf).
Theorem child_root_full3 n :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=3 -> C+4<=q -> childRootF n (3*P+7).
Proof.
 intros k q C P K NF Fu L12 M Cq. unfold childRootF. cbv zeta. fold k q C P.
 split;[exact NF|]. split;[clear;lia|]. split;[exact Cq|]. intros U y e Y Lim A.
 destruct (lin3xs6_z_w41_root.extra_bottom3 k U y e K NF Fu L12 M Y Lim A) as (o & l & e' & Run & Mg & D). fold C P in Mg,D.
 exists o,l,e'. split;[exact Run|]. split.
 - replace (y+(3*P+7)+(P+3)) with (y+4*P+10) by (clear;lia).
   exact (lin3xs6_z_i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg).
 - refine (eq_trans _ D). unfold seedAt. cbv zeta. fold C.
   destruct (first_dec k C) as [X|_];[contradiction|].
   destruct (full_dec k C) as [X|X];[reflexivity|contradiction].
Qed.
Theorem child_bottomF n (TD:tailRel) hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 33<=c0<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh c0 -> childRootF n rc ->
 TD U h a t g R -> (L6K k<=g)%N ->
 C<q /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2 /\ baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (secondOut k C U) 0inf).
Proof.
 intros m' k q C P K7 C0 Pass (NF & Rc & Cq & Root) Td Pay. cbv zeta in NF,Rc,Cq,Root. fold k q C P in NF,Rc,Cq,Root.
 destruct (seedAt k U) as [[u m] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m base Seed Td Pay) as (Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold m' k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft m' hh) in *.
 pose proof (turns_small n hh) as U1. fold m' k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (lin3x04_heads.seed_date k U NF) as Eu. cbv zeta in Eu. fold C in Eu. rewrite Seed in Eu. cbn [fst] in Eu.
 specialize (Root U y e). rewrite Seed in Root. cbn [snd] in Root.
 rewrite Eu in Low,Up,Lt.
 assert (Tq:S (q-S C)<=P0K k+1) by lia.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1. change (976<=P) in F1.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;clear -Cq;lia).
 assert (Ylo:Pnx P+36<=y) by (clear -Low E4 EP F1 C0;unfold Pnx;lia).
 assert (Yhi:y+4*P+16<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 destruct (Root Ylo Yhi Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by (clear -Cq;lia);ring).
 split;[clear -Cq;lia|].
 exists e2,(y+rc+(P+3)). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Mg|].
 split;[split;[clear -Ylo Yhi Rc F1;unfold Pnx in Ylo;lia|unfold baseH;cbv zeta;fold k q C P m' uu;clear -Low Up ES;lia]|]. rewrite I,I2. reflexivity.
Qed.
Local Opaque rearAfter horizonX.
Local Transparent secondOut.
Theorem child_secondF n (TD:tailRel) hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 7<=k -> 33<=c0<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh c0 -> childRootF n rc -> secondToll k=true ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2+m/2 /\ baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc+m/2) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (rearAfter d r2 x (x/2) (S (m-x)) (rowBase k U)) 0inf).
Proof.
 intros m' k q C P d r2 m x K7 C0 Pass Root Toll Td Pay.
 destruct (child_bottomF n TD hh rc c0 U h a t g R Fb K7 C0 Pass Root Td Pay)
   as (Lt & e & y & obj & len & Run & Mg & ((Ylo & Yhi) & Yc & Yu) & I).
 fold m' k q C P in Run,Mg,Ylo,Yhi,I,Lt.
 assert (Cq:C<=P0K k) by (pose proof (last_small k) as Ls;fold q in Ls;lia).
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y+m<=limit (Pnx P)).
 { clear -Yhi Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 assert (Y64:64<=y) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=P) in F1;lia).
 destruct (lin3xs6_z_f80_f24_pass.second_gaps 21 k C y e ltac:(lia) K7 Y64 Lim Mg) as (o2 & l2 & e2 & Path & Mg2 & Wm & I2).
 fold d r2 m x in Mg2,Wm,I2.
 exists e2,(y+wideMarker d r2 m). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Mg2|].
 split;[split;[clear -Ylo Yhi Wm;lia|fold k P in Yc,Yu;clear -Yc Yu Wm;lia]|]. rewrite I. unfold secondOut. cbv zeta. rewrite Toll. rewrite I2. reflexivity.
Qed.
Local Opaque secondOut.
Theorem head_stdF n (TD:tailRel) hh rc cb mg3 fr3 :
 let k:=level n in
 7<=k -> 33<=cb<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh cb -> childRootF n rc -> secondToll k=true -> childSecond n mg3 fr3 ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_rows.lowbS n TD hh rc cb mg3 fr3.
Proof.
 intros k K7 C0 Pass Root St Sec. unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. intros U h a t g R Fb Td L6.
 rewrite lin3v23_rows.low10_std.
 destruct (child_secondF n TD hh rc cb U h a t g R Fb K7 C0 Pass Root St Td L6)
   as (e & y & o0 & l0 & Run0 & M0 & (Y & Yc & Yu) & I0).
 pose proof (proj1 (proj2 Root)) as Rc. cbv zeta in Rc.
 destruct Sec as (R3 & Sec).
 destruct (Sec y e Y M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists e1,y1,(fun z:side=>o0 (o1 z)),(l0+l1).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run0 Run1)|]. split;[exact R3|]. split;[exact M1|].
 split;[unfold low10H;cbv zeta;split;[apply Nat.max_lub;[clear -Y W1;lia|clear -Yc W1 Rc;lia]|clear -Y W1;lia]|].
 split;[clear -Yu W1;lia|]. rewrite <-(D1 U). exact I0.
Qed.
Theorem child_step_genF n0 z (TD:tailRel) hh rc cb fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3w37_stop.siteLawX n TD -> lin3xs6_z_w37_stop.childStopX n TD hh cb -> childRootF n rc -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb.
Proof.
 intros n k q v Ek K4 Z1 C0 Hh EP S2 RC Law Pass Root St SE Rows Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (lin3xs6_z_w07_pair.child_second_any n z Ek SE) as Sec.
 pose proof (head_stdF n TD hh rc cb _ _ K7 C0 Pass Root St Sec) as Head.
 assert (Rc:rc<=3*upperP k+9).
 { pose proof (proj2 (proj1 (proj2 Root))) as Rc. cbv zeta in Rc. change (rc<=3*upperP k+7) in Rc. clear -Rc. lia. }
 exact (lin3xs6_z_w37_chain.child_step_sizedX _ _ n0 z TD hh rc cb _ _ fo ws yhi src Ek K4 Z1 (proj2 C0) Rc Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem child_step_liftF n0 z rc fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (lin3e705_gate.tailPairs q) ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q) ->
 childRootF n rc -> secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (PK k+4) (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) rc (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) rc (PK k+4).
Proof.
 intros n k q v Ek K4 Z1 EP S2 RC W Rm U4 Ln Root St SE Rows Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (C0:33<=PK k+4<=4*PK k+9) by (clear -PKb;lia). assert (Hh:8*q+36<=2*(18+4*q)<=8*q+42) by (clear;lia).
 assert (Sg:lin3f18_sweep.seedGap k) by (intro X;exfalso;exact (proj1 Root X)).
 exact (child_step_genF n0 z (lin3w37_stop.wideTail n) (18+4*q) rc (PK k+4) fo ws yhi src Ek K4 Z1 C0 Hh EP S2 RC
   (lin3w41_stop.lift_child_site n z Ek K4 W Rm Ln RC Sg) (lin3xs6_z_w41_stop.lift_child_stop n z Ek K4 W Rm U4 Ln RC Sg) Root St SE Rows Start Nx).
Qed.
