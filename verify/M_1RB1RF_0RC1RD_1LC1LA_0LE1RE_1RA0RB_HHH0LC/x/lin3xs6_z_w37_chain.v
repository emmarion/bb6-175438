(* lin3xs6_z_w37_chain: lin3w37_chain WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w37_chain. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e108_l1s lin3e112_cls lin3e112_join lin3e121_ind lin3e137_cnt lin3e202_path lin3e20_zone lin3e218_space lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e37_lean lin3e38_lvl lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e626_kind lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e696_law lin3e699_guard lin3e705_end lin3e705_gate lin3e706_join lin3e706_single lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e729_caller lin3e730_pass lin3e756_wide lin3e768_choose lin3e769_width lin3e776_step lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3e91_chain lin3e93_sweep lin3f02_site lin3f07_class lin3f07_parent lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f28_entry lin3f29_class lin3f29_tail lin3f30_class lin3f30_ten lin3f31_ten lin3xs6_z_f31_ten lin3f34_entry lin3f40_gap lin3f40_pay lin3xs6_z_f40_pay lin3f44_endv lin3f45_class lin3f49_data lin3f49_tail lin3f58_rear lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f79_base lin3f80_f24_pass lin3xs6_z_f80_f24_pass lin3f80_f74_low lin3xs6_z_f80_f74_low lin3f81_top lin3xs6_z_f81_top lin3f83_kind lin3xs6_z_f83_kind lin3f84_kind lin3xs6_z_f84_kind lin3f85_top lin3xs6_z_f85_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3xs6_z_i30_top lin3i45_band lin3r_rules lin3v17_child lin3xs6_z_v17_child lin3v17_cstep lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild lin3v22_cap lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3v23_size lin3w07_pair lin3xs6_z_w07_pair lin3w37_stop lin3xs6_z_w37_stop lin3x04_size lin3x04_step lin3xs6_z_x04_step lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e91_chain lin3e107_cfold lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e671_law lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e730_pass lin3e107_cfold lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e730_pass lin3e786_switch lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e91_chain lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e107_cfold lin3f02_site lin3e112_join lin3e112_cls lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e787_seed lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e730_pass lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3e626_kind lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3e776_step lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f29_tail lin3f30_ten lin3f34_entry lin3f31_ten lin3xs6_z_f31_ten lin3f49_tail lin3f49_data lin3e584_row lin3f30_class lin3e786_switch lin3e786_test lin3e137_cnt lin3e705_end lin3e112_cls lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e768_choose lin3f58_rear lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3xs6_z_f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f49_data lin3f58_rear lin3f27_link lin3xs6_z_f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f31_ten lin3xs6_z_f31_ten lin3f85_top lin3xs6_z_f85_top lin3i30_top lin3xs6_z_i30_top lin3v17_child lin3xs6_z_v17_child lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild.
From L3 Require Import lin3w37_chain.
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
Theorem child_bottomX n (TD:tailRel) hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 33<=c0<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh c0 -> childRootH n rc c0 ->
 TD U h a t g R -> (L6K k<=g)%N ->
 C<q /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2 /\ baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (secondOut k C U) 0inf).
Proof.
 intros m' k q C P K7 C0 Pass (First & Rc & Root) Td Pay.
 destruct (seedAt k U) as [[u m] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m base Seed Td Pay) as (Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold m' k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft m' hh) in *.
 pose proof (turns_small n hh) as U1. fold m' k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 unfold seedAt in Seed. cbv zeta in Seed. fold k C in Seed.
 destruct (first_dec k C) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-.
 rewrite <-Eu in Low,Up,Lt,Tq.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1. change (976<=P) in F1.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E2:2*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Ylo:2*P+39<=y) by (clear -Low E2 EP F1 C0;lia).
 assert (Yhi:y+3*P+12<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 assert (Low2:S (q-C)*(P+3)+c0<=y) by (clear -Low;lia).
 destruct (Root U y e Ylo Low2 Yhi Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 fold k q C P in Mg,I2.
 change (2*P+6<=rc<=3*P+7) in Rc.
 split;[exact Lt|].
 exists e2,(y+rc). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Mg|].
 split;[split;[clear -Ylo Yhi Rc;lia|unfold baseH;fold k q C P m' uu;clear -Low Up;lia]|]. rewrite I,I2. reflexivity.
Qed.
Local Opaque rearAfter horizonX.
Local Transparent secondOut.
Theorem child_secondX n (TD:tailRel) hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 7<=k -> 33<=c0<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh c0 -> childRootH n rc c0 -> secondToll k=true ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2+m/2 /\ baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc+m/2) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (rearAfter d r2 x (x/2) (S (m-x)) (rowBase k U)) 0inf).
Proof.
 intros m' k q C P d r2 m x K7 C0 Pass Root Toll Td Pay.
 destruct (child_bottomX n TD hh rc c0 U h a t g R Fb K7 C0 Pass Root Td Pay)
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
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3xs6_z_v23_chain.low10R lowa lowb).
Local Notation endSizeR := (lin3xs6_z_v23_chain.endSizeR lowa lowb).
Local Notation childOutR := (lin3xs6_z_v23_chain.childOutR lowa lowb).
Definition childHeadX n (TD:tailRel) hh rc cb (mg3:Z) fr3 : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 forall U h a t g R Fb,
  TD U h a t g R -> (L6K k<=g)%N ->
   exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rOK mg3 /\
   frontAt mg3 (Pnx P2) fr3 y e /\ low10R n hh cb<=y<=hi3 /\
   y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10 /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
Theorem child_frontX n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb ws Rf :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 childHeadX n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (rowsRuns ws Rf) 0inf ->
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len e y,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den Rf 0inf) /\
  rOK (rowsMg mg3 ws) /\
  frontAt (rowsMg mg3 ws) (liftP (length ws) (Pnx P2)) fo y e /\
  low10R n hh cb<=y<=hi3+rowsGrow ws /\ y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws.
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO Td L6.
 destruct (Head U h a t g R Fb Td L6) as (e1 & y1 & o1 & l1 & Run1 & R3 & M1 & Y1 & Yu1 & I1).
 fold m' k q C P P2 m x T hi hi3 in Run1,M1,Y1,Yu1,I1.
 destruct (proj2 RO y1 e1 Y1 M1) as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
 exists (fun z:side=>o1 (o2 z)),(l1+l2),e2,y2.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite <-(D2 Rf),<-EU;exact I1|].
 split;[exact (proj1 RO R3)|]. split;[exact M2|]. split;[clear -Y1 W2;lia|clear -Yu1 W2;lia].
Qed.
Theorem child_blankX n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb ws D w Tf fr10 bd yhi kind N :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 childHeadX n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (rowsRuns ws (runsZ D w Tf)) 0inf ->
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo ->
 liftP (length ws) (Pnx P2)=D ->
 tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3+rowsGrow ws) fr10 bd yhi ->
 suffix kind N=den Tf 0inf ->
 looseK (fK fr10)=lin3e93_sweep.KE -> farOKd kind (looseK (fK fr10)) ->
 128<=N -> N+2<=PEof (Pnx D) -> yhi+N+5<=limit N ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len st r X kd hd y b,
  StepOKC (scE m' Fb) obj len st /\
  obj 0inf=incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf /\
  rOK r /\ (0<=X)%Z /\ margin r X kd hd y b st /\ low10R n hh cb+tenLow D w+Pnx D+N+6<=y /\
  y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws+(tenLen w+3*D+Pnx D+12)+N+8 /\ lin3f83_kind.endKind kind 0 kd hd /\
  (forall W G,lin3e93_sweep.Rep (scE m' Fb) W G -> (Z.of_nat len<=p4 (y+7)+6*p4 (PEof (Pnx D)))%Z).
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO LP TG Tail HK OK N128 NP Lim Td L6.
 destruct (child_frontX n TD hh rc cb mg3 fr3 fo U h a t g R Fb ws (runsZ D w Tf) Head EU RO Td L6)
   as (o1 & l1 & e & y & Run1 & I1 & R0 & M & Y10 & Yu10).
 fold m' k q C P P2 m x T hi hi3 in Run1,I1,R0,M,Y10,Yu10.
 rewrite LP in M.
 assert (L64:64<=low10R n hh cb).
 { destruct TG as (?&?&?&?&?&_&_&_&_&H&_). exact H. }
 destruct (lin3xs6_z_f80_f74_low.ten_link2 _ D _ w (low10R n hh cb) (hi3+rowsGrow ws) fr10 bd yhi y e TG Y10 M)
   as (o2 & l2 & e2 & mg' & y2 & Run2 & Rm & M2 & Y2 & Yh2 & D2).
 rewrite HK in M2,OK.
 destruct (lin3xs6_z_f84_kind.far_end_d4 mg' (PEof (Pnx D)) kind 0 y2 bd N e2 Tf Rm N128 NP ltac:(lia) ltac:(lia)
   (Nat.le_0_l 1) OK Tail M2)
   as (o3 & l3 & st & r' & X' & k' & h' & q' & b' & Run3 & E & Rr & Xp & M3 & Sz & EK & L3).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2) as Run12.
 exists (fun z:side=>o1 (o2 (o3 z))),(l1+l2+l3),st,r',X'. exists k',h',q',b'.
 split;[exact (StepOKC_trans _ _ _ _ _ _ _ (lin3f79_base.StepOKL_weak _ _ _ _ Run12) Run3)|].
 split;[rewrite E,<-D2;symmetry;exact I1|].
 split;[exact Rr|]. split;[exact Xp|]. split;[exact M3|]. split;[clear -Y10 Yu10 Y2 Sz;lia|].
 split;[clear -Y10 Yu10 Y2 Sz;lia|]. split;[exact EK|].
 intros W G HR.
 pose proof (lin3xs6_z_f81_top.len_between _ _ _ W G _ _ _ _ _ _ HR (lin3f79_base.StepOKL_law _ _ _ _ W G Run12 HR) Rm (Z.lt_le_incl _ _ (p4_pos _)) M2) as LB.
 pose proof (lin3f81_top.p4_mono (y2+9) (q'+7) ltac:(clear -Sz;lia)) as PM.
 clear -LB PM L3. lia.
Qed.
Definition childRowsW n z hh cb mg3 fr3 fo yhi (ws:list rowD) : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (profile k (S z+(k-7-z))) in
 lin3e768_choose.extra k=false /\ (forall w R,shortRows k z w R=rowsRuns ws (runsZ D w R)) /\
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo /\
 liftP (length ws) (Pnx P2)=D /\ rowsGrow ws<=rowsGrow (rearRows k z) /\
 forall w,tenFull k z (k-7-z) w ->
  tenShape w /\ exists bd,tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3+rowsGrow ws) F1 bd yhi.
Lemma rows_yhiW n z hh cb mg3 fr3 fo yhi ws :
 childRowsW n z hh cb mg3 fr3 fo yhi ws -> childRowsW n z hh cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) ws.
Proof.
 unfold childRowsW. cbv zeta. intros (E & RN & RO & LP & GR & TF).
 split;[exact E|]. split;[exact RN|]. split;[exact RO|]. split;[exact LP|]. split;[exact GR|].
 intros w Ex. destruct (TF w Ex) as (TS & bd & TG). split;[exact TS|]. exists bd.
 destruct TS as (gs0 & yy & gg & rest & Ew & Lg).
 destruct TG as (gs & G & oa & ob & u & Ew2 & R0 & R3 & L & Lo & Rm & Lr & Hi1 & Hi2 & Yh & Tg & Bg & Fr & Nv & Band & Dg).
 assert (LG:length gs<=6).
 { rewrite Ew in Ew2. injection Ew2 as E1 _ _ _. rewrite E1,List.length_app in Lg. cbn in Lg. lia. }
 exists gs,G,oa,ob,u.
 split;[exact Ew2|]. split;[exact R0|]. split;[exact R3|]. split;[exact L|]. split;[exact Lo|]. split;[exact Rm|].
 split;[exact Lr|]. split;[exact Hi1|]. split;[exact Hi2|].
 split;[unfold lin3v22_cap.yhiOf;cbv zeta;clear -LG GR;lia|].
 split;[exact Tg|]. split;[exact Bg|]. split;[exact Fr|]. split;[exact Nv|]. split;[exact Band|exact Dg].
Qed.
Lemma rows_paidW n z hh cb mg3 fr3 fo yhi : lin3xs6_z_v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 fo yhi ->
 childRowsW n z hh cb mg3 fr3 fo yhi (rearRows (level n) z).
Proof.
 intros (E & RN & RO & LP & TF). destruct (returned_flags (level n) E) as (_ & _ & RC).
 split;[exact E|]. split;[intros w R;exact (rear_rows _ z w R RC RN)|]. split;[exact RO|]. split;[exact LP|]. split;[apply le_n|exact TF].
Qed.
Theorem child_endX n (TD:tailRel) hh rc cb mg3 fr3 fo ws (t:bool) u r z yhi res R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 7<=k -> k mod 4=0 ->
 childHeadX n TD hh rc cb mg3 fr3 ->
 childRowsW n z hh cb mg3 fr3 fo yhi ws ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenSeenF k z R U ->
 c0 -[tm]->+ mid -> lin3w37_stop.childSiteX n TD U mid ->
 (forall kd hd y len,endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (E & RN & RO & LP & GR & TF) Lim Stb (w0 & w & EU & ER & Ex) Reach End Lo.
 destruct (returned_flags k E) as (TS & BC & RC).
 rewrite (short_is_rear _ _ _ _ TS BC),ER,<-(short_is_rear _ _ _ _ TS BC) in EU.
 fold k in RN. rewrite (RN w R) in EU.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z+(k-7-z)))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 assert (EU2:den U 0inf=den (rowsRuns ws (runsZ (dP (profile k (S z+(k-7-z)))) w R)) 0inf) by (rewrite EU;reflexivity).
 destruct (child_blankX n TD hh rc cb mg3 fr3 fo U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) ws _ w R F1 bd yhi kind N
   Head EU2 RO LP TG Sf eq_refl OK ltac:(unfold Ct,Pnx in B1;lia) ltac:(fold k Ct;unfold PEof;lia) ltac:(lia) Td L6)
   as (obj & len & st & r' & X' & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & Su & EK & LB).
 assert (Hy:endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len).
 { destruct TSh as (gs0 & yy & gg & rest & Ew & Lg). rewrite Ew in Sz,Su. cbn [tenLow tenLen] in Sz,Su.
   rewrite Lg in Su.
   pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
   split;[exists kind,N;split;[exact TSet|];split;[exact EK|];split;[exact Sz|refine (Nat.le_trans _ _ _ Su _);cbv zeta;repeat (apply Nat.add_le_mono;[|apply le_n]);apply Nat.add_le_mono_l;exact GR]|exact (LB _ _ HRp)]. }
 destruct (four_single n K4) as (E4 & _).
 destruct (Lo kd hd y len Hy) as [Lo1 Lo2].
 destruct (margin_pays (S n) (lin3e91_chain.Fb1R (S n)) _ _ _ mid len st r' X' kd hd y b res E4 At Hr HX HM Lo1 Lo2)
   as (HE & Hc & Hg).
 destruct (child_gap0 (S n) (lin3e91_chain.Fb1R (S n)) _ _ _ mid obj len st E4 At HS E0 HE Hc) as (dst & Run & gd & Eg & ->).
 eexists. split;[exact Run|]. split;[exact (progress_trans _ _ _ _ Reach Run)|].
 exists (Z.to_nat (lin3f07_class.ggR (S n) (lin3e91_chain.Fb1R (S n)) len st-lin3e121_ind.costL (S n) (lin3e91_chain.Fb1R (S n)))),gd,len,st,r',X'.
 exists kd,hd,y,b.
 split;[exact Eg|]. split;[unfold lin3e202_path.at_B;rewrite <-next_front;reflexivity|].
 split;[exact (lin3f07_parent.Fin_endTail st)|]. split;[unfold lin3e218_space.ample;lia|].
 split;[reflexivity|]. split;[exact Hr|]. split;[exact HX|]. split;[exact HM|exact Hy].
Qed.
Theorem child_stepX n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws yhi res (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3w37_stop.siteLawX n TD ->
 childHeadX n TD hh rc cb mg3 fr3 ->
 childRowsW n z hh cb mg3 fr3 fo yhi ws ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 (forall t u r kd hd y len,WkI n z t u -> endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
   3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ childOutR n z hh rc cb res dst.
Proof.
 intros n k q Ct Ek K4 Z1 EP S2 RC Law Head Rows Lim Lo Start Nx.
 assert (K7:7<=k) by lia.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_to_site_v n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3f49_tail.short_v k b v _ z Inner R U ltac:(discriminate) Data) as (_ & Stb & Seen).
   destruct (child_endX n TD hh rc cb mg3 fr3 fo ws b v _ z yhi res R U dst0 K7 K4 Head Rows Lim Stb
     (seen_free _ _ _ _ Seen) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo b v _ kd hd y len (or_introl Bv) H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists b,v,_. exact (conj (or_introl Bv) (conj H1 H2)).
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3i14_f49_tail.entry_to_site_v n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3i14_f49_tail.short_v k true u _ z Inner R U ltac:(discriminate) Data)
     as (_ & Stb & (w & w' & EU & ER & _ & Ex)).
   pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Ek Stb) as St0.
   assert (WI:WkI n z true (S u)) by (right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]).
   destruct (child_endX n TD hh rc cb mg3 fr3 fo ws true (S u) _ z yhi res R U dst0 K7 K4 Head Rows Lim St0
     (ex_intro _ w (ex_intro _ w' (conj EU (conj ER Ex))))
     (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo true (S u) _ kd hd y len WI H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists true,(S u),_. exact (conj WI (conj H1 H2)).
Qed.
Theorem child_step_sizedX n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=3*P+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3w37_stop.siteLawX n TD ->
 childHeadX n TD hh rc cb mg3 fr3 ->
 childRowsW n z hh cb mg3 fr3 fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ childOutR n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (rows_yhiW n z hh cb mg3 fr3 fo yhi ws Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (child_stepX n0 z TD hh rc cb mg3 fr3 fo ws (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3x04_size.hand_factsR36 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3x04_size.hand_winR36 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
End Low.
Theorem head_stdX n (TD:tailRel) hh rc cb mg3 fr3 :
 let k:=level n in
 7<=k -> 33<=cb<=4*PK k+9 -> lin3xs6_z_w37_stop.childStopX n TD hh cb -> childRootH n rc cb -> secondToll k=true -> childSecond n mg3 fr3 ->
 childHeadX lin3v23_rows.lowaS lin3v23_rows.lowbS n TD hh rc cb mg3 fr3.
Proof.
 intros k K7 C0 Pass Root St Sec. unfold childHeadX. cbv zeta. intros U h a t g R Fb Td L6.
 rewrite lin3v23_rows.low10_std.
 destruct (child_secondX n TD hh rc cb U h a t g R Fb K7 C0 Pass Root St Td L6)
   as (e & y & o0 & l0 & Run0 & M0 & (Y & Yc & Yu) & I0).
 pose proof (proj1 (proj2 Root)) as Rc. cbv zeta in Rc.
 destruct Sec as (R3 & Sec).
 destruct (Sec y e Y M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists e1,y1,(fun z:side=>o0 (o1 z)),(l0+l1).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run0 Run1)|]. split;[exact R3|]. split;[exact M1|].
 split;[unfold low10H;cbv zeta;split;[apply Nat.max_lub;[clear -Y W1;lia|clear -Yc W1 Rc;lia]|clear -Y W1;lia]|].
 split;[clear -Yu W1;lia|]. rewrite <-(D1 U). exact I0.
Qed.
Theorem child_step_genX n0 z (TD:tailRel) hh rc cb fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3w37_stop.siteLawX n TD -> lin3xs6_z_w37_stop.childStopX n TD hh cb -> childRootH n rc cb -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n ->
 childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb.
Proof.
 intros n k q v Ek K4 Z1 C0 Hh EP S2 RC Law Pass Root St SE Rows Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (lin3xs6_z_w07_pair.child_second_any n z Ek SE) as Sec.
 pose proof (head_stdX n TD hh rc cb _ _ K7 C0 Pass Root St Sec) as Head.
 assert (Rc:rc<=3*upperP k+9).
 { pose proof (proj2 (proj1 (proj2 Root))) as Rc. cbv zeta in Rc. change (rc<=3*upperP k+7) in Rc. clear -Rc. lia. }
 exact (child_step_sizedX _ _ n0 z TD hh rc cb _ _ fo ws yhi src Ek K4 Z1 (proj2 C0) Rc Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem child_step_wideG n0 z rc fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3i45_band.wideFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (lin3e705_gate.tailPairs q) ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q) -> seedGap k ->
 childRootH n rc (PK k+4) -> secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) (PK k+4) (21+botMg v)%Z (botFront FE v) fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) rc (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*q) rc (PK k+4).
Proof.
 intros n k q v Ek K4 Z1 EP S2 RC W Rm U4 Ln Sg Root St SE Rows Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (C0:33<=PK k+4<=4*PK k+9) by (clear -PKb;lia). assert (Hh:8*q+36<=2*(18+4*q)<=8*q+42) by (clear;lia).
 exact (child_step_genX n0 z (lin3w37_stop.wideTail n) (18+4*q) rc (PK k+4) fo ws yhi src Ek K4 Z1 C0 Hh EP S2 RC
   (lin3w37_stop.wide_child_site n z Ek K4 W Rm Ln RC Sg) (lin3xs6_z_w37_stop.wide_child_stop n z Ek K4 W Rm U4 Ln RC Sg) Root St SE Rows Start Nx).
Qed.
