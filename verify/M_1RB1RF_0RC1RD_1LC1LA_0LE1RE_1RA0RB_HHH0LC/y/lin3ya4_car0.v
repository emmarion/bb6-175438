(* lin3ya4_car0, by hand (stage lin3ya4): THE CHILD STEP WHEN THE ENTRY'S ROWS AND THE WALKED ROWS DIFFER (row two carries: its visit gives row three one more turn).
   HeadS sl, RowsS sl : lin3xs6_z_w37_chain.childHeadX and lin3ya4_gen.RowsG with sl moved from the rows' growth to the head's (sl = 0: the old ones).
   CrossG ws0 ws : from beforeTwo over ws0 to the child's site over ws.   slack_step : the child step (lin3ya4_gen.gen_step is ws0 = ws, sl = 0).
   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e112_cls lin3e121_ind lin3e202_path lin3e218_space lin3e223_place lin3e584_row lin3e668_law lin3e671_law lin3e714_train lin3e756_wide lin3e768_choose lin3e91_chain lin3e93_sweep lin3f02_site lin3f07_class lin3f07_parent lin3f27_link lin3xs6_z_f31_ten lin3f79_base lin3xs6_z_f80_f74_low lin3f81_top lin3xs6_z_f81_top lin3f83_kind lin3xs6_z_f84_kind lin3i22_rear lin3xs6_z_i30_top lin3v19_floor lin3v22_cap lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_rowt lin3v23_size lin3w37_stop lin3z07_cap.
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
From L3 Require lin3xs6_z_w37_chain lin3ya4_gen lin3ya8_z_xu8_entry lin3v23_size lin3v22_cap lin3v19_floor lin3z07_cap lin3w56_size lin3v23_low lin3e786_fields lin3e729_inner lin3i22_rear lin3v05_end lin3xs6_z_v23_chain lin3xs6_z_v23_rowt.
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
Local Transparent secondOut.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation childSiteX := lin3w37_stop.childSiteX.
Local Notation childHeadX := lin3xs6_z_w37_chain.childHeadX.
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3xs6_z_v23_chain.low10R lowa lowb).
Local Notation endSizeR := (lin3xs6_z_v23_chain.endSizeR lowa lowb).
Local Notation childOutR := (lin3xs6_z_v23_chain.childOutR lowa lowb).
Definition HeadS (sl:nat) n (TD:tailRel) hh rc cb (mg3:Z) fr3 : Prop :=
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
   frontAt mg3 (Pnx P2) fr3 y e /\ low10R n hh cb<=y<=hi3-sl /\
   y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10 /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
Definition RowsS (sl:nat) n z hh cb mg3 fr3 fo yhi (ws:list rowD) : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (lin3e584_row.profile k (S z+(k-7-z))) in
 lin3e768_choose.extra k=false /\ sl<=hi3 /\
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) (hi3-sl) ws fo /\
 liftP (length ws) (Pnx P2)=D /\ rowsGrow ws<=rowsGrow (rearRows k z)+sl /\
 forall w,tenFull k z (k-7-z) w ->
  tenShape w /\ exists bd,lin3xs6_z_f31_ten.tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3-sl+rowsGrow ws) F1 bd yhi.
Theorem frontS sl n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb ws Rf :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 HeadS sl n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (rowsRuns ws Rf) 0inf ->
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) (hi3-sl) ws fo ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len e y,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den Rf 0inf) /\
  rOK (rowsMg mg3 ws) /\
  frontAt (rowsMg mg3 ws) (liftP (length ws) (Pnx P2)) fo y e /\
  low10R n hh cb<=y<=hi3-sl+rowsGrow ws /\ y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws.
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
Theorem blankS sl n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb ws D w Tf fr10 bd yhi kind N :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 HeadS sl n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (rowsRuns ws (runsZ D w Tf)) 0inf ->
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) (hi3-sl) ws fo ->
 liftP (length ws) (Pnx P2)=D ->
 tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3-sl+rowsGrow ws) fr10 bd yhi ->
 suffix kind N=den Tf 0inf ->
 looseK (fK fr10)=lin3e93_sweep.KE -> farOKd kind (looseK (fK fr10)) ->
 128<=N -> N+2<=PEof (Pnx D) -> yhi+N+5<=limit N ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len st r X kd hd y b,
  StepOKC (scE m' Fb) obj len st /\
  obj 0inf=incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf /\
  rOK r /\ (0<=X)%Z /\ margin r X kd hd y b st /\ low10R n hh cb+tenLow D w+Pnx D+N+6<=y /\
  y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws+(tenLen w+3*D+Pnx D+12)+N+8 /\ lin3f83_kind.endKind kind 0 kd hd /\
  (forall W G,lin3e93_sweep.Rep (scE m' Fb) W G -> (Z.of_nat len<=p4 (y+7)+6*p4 (PEof (Pnx D)))%Z).
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO LP TG Tail HK OK N128 NP Lim Td L6.
 destruct (frontS sl n TD hh rc cb mg3 fr3 fo U h a t g R Fb ws (runsZ D w Tf) Head EU RO Td L6)
   as (o1 & l1 & e & y & Run1 & I1 & R0 & M & Y10 & Yu10).
 fold m' k q C P P2 m x T hi hi3 in Run1,I1,R0,M,Y10,Yu10.
 rewrite LP in M.
 assert (L64:64<=low10R n hh cb).
 { destruct TG as (?&?&?&?&?&_&_&_&_&H&_). exact H. }
 destruct (lin3xs6_z_f80_f74_low.ten_link2 _ D _ w (low10R n hh cb) (hi3-sl+rowsGrow ws) fr10 bd yhi y e TG Y10 M)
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
Lemma rows_yhiS sl n z hh cb mg3 fr3 fo yhi ws :
 RowsS sl n z hh cb mg3 fr3 fo yhi ws -> RowsS sl n z hh cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) ws.
Proof.
 unfold RowsS. cbv zeta. intros (E & Sl & RO & LP & GR & TF).
 split;[exact E|]. split;[exact Sl|]. split;[exact RO|]. split;[exact LP|]. split;[exact GR|].
 intros w Ex. destruct (TF w Ex) as (TS & bd & TG). split;[exact TS|]. exists bd.
 destruct TS as (gs0 & yy & gg & rest & Ew & Lg).
 destruct TG as (gs & G & oa & ob & u & Ew2 & R0 & R3 & L & Lo & Rm & Lr & Hi1 & Hi2 & Yh & Tg & Bg & Fr & Nv & Band & Dg).
 assert (LG:length gs<=6).
 { rewrite Ew in Ew2. injection Ew2 as E1 _ _ _. rewrite E1,List.length_app in Lg. cbn in Lg. lia. }
 exists gs,G,oa,ob,u.
 split;[exact Ew2|]. split;[exact R0|]. split;[exact R3|]. split;[exact L|]. split;[exact Lo|]. split;[exact Rm|].
 split;[exact Lr|]. split;[exact Hi1|]. split;[exact Hi2|].
 split;[unfold lin3v22_cap.yhiOf;cbv zeta;clear -LG GR Sl;lia|].
 split;[exact Tg|]. split;[exact Bg|]. split;[exact Fr|]. split;[exact Nv|]. split;[exact Band|exact Dg].
Qed.
Theorem endS sl n (TD:tailRel) hh rc cb mg3 fr3 fo ws (t:bool) u r z yhi res w R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 7<=k -> k mod 4=0 ->
 HeadS sl n TD hh rc cb mg3 fr3 ->
 RowsS sl n z hh cb mg3 fr3 fo yhi ws ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenFull k z (k-7-z) w -> U=rowsRuns ws (runsZ (dP (lin3e584_row.profile k (S z+(k-7-z)))) w R) ->
 c0 -[tm]->+ mid -> lin3w37_stop.childSiteX n TD U mid ->
 (forall kd hd y len,endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (E & Sl & RO & LP & GR & TF) Lim Stb Ex EU Reach End Lo.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z+(k-7-z)))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 assert (EU2:den U 0inf=den (rowsRuns ws (runsZ (dP (profile k (S z+(k-7-z)))) w R)) 0inf) by (rewrite EU;reflexivity).
 destruct (blankS sl n TD hh rc cb mg3 fr3 fo U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) ws _ w R F1 bd yhi kind N
   Head EU2 RO LP TG Sf eq_refl OK ltac:(unfold Ct,Pnx in B1;lia) ltac:(fold k Ct;unfold PEof;lia) ltac:(lia) Td L6)
   as (obj & len & st & r' & X' & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & Su & EK & LB).
 assert (Hy:endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len).
 { destruct TSh as (gs0 & yy & gg & rest & Ew & Lg). rewrite Ew in Sz,Su. cbn [tenLow tenLen] in Sz,Su.
   rewrite Lg in Su.
   pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
   split;[exists kind,N;split;[exact TSet|];split;[exact EK|];split;[exact Sz|fold k in Su,GR;cbv zeta;fold k;clear -Su GR;lia]|exact (LB _ _ HRp)]. }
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
End Low.
(* from beforeTwo over the rows the entry gives (ws0) to the child's site over the rows the child walks (ws) *)
Definition CrossG n (TD:tailRel) ws0 ws : Prop := forall X c,lin3e729_inner.beforeTwo n (rowsRuns ws0 X) c -> exists dst,c -[tm]->+ dst /\ childSiteX n TD (rowsRuns ws X) dst.
Theorem slack_step la lb sl n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws0 ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 -> CrossG n TD ws0 ws ->
 HeadS la lb sl n TD hh rc cb mg3 fr3 -> RowsS la lb sl n z hh cb mg3 fr3 fo yhi ws -> lin3ya8_z_xu8_entry.Pass n0 z ws0 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR la lb n z hh rc cb (lin3v19_floor.resOf n) dst /\ lin3v23_low.handOKR la lb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh Site Head Rows Ps Start Nx. assert (K7:7<=k) by lia. assert (E0k:k-7-z=0) by lia.
 destruct (lin3f02_site.four_single n K4) as (Ev & _). pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR la lb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (rows_yhiS la lb sl n z hh cb mg3 fr3 fo yhi ws Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (lin3ya4_gen.kid_two n0 z ws0 src Ek Z1 Ps Nx) as (mid & t & u & r & w & R & R1 & Bt & Full & Stb & WI).
 destruct (Site _ mid Bt) as (dst0 & R2 & End).
 destruct (endS la lb sl n TD hh rc cb mg3 fr3 fo ws t u r z (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) w R _ dst0 K7 K4 Head Rows2 Lim Stb
  ltac:(fold k;rewrite E0k;exact Full) ltac:(fold k;rewrite E0k,Nat.add_0_r;reflexivity) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ R1 R2)) End (fun kd hd y len H=>Lo t u r kd hd y len WI H)) as (dst & R3 & _ & Fin).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 R3))|]. split.
 - refine (lin3xs6_z_i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). eexists t,u,_. exact (conj WI (conj H1 H2)).
 - split;[exact Band|]. split.
   + exact (lin3w56_size.hand_factsR6 la lb n z hh rc cb Ek Ev E Hh C0 Rc).
   + intros kd hd y len H. exact (lin3w56_size.hand_winR6 la lb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
