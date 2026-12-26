(* lin3xs6_z_v23_chain: lin3v23_chain WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v23_chain. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e108_l1s lin3e112_cls lin3e112_join lin3e121_ind lin3e202_path lin3e20_zone lin3e218_space lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e41_tow lin3e584_row lin3e626_kind lin3e653_start lin3e668_law lin3e671_law lin3e690_price lin3e696_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e756_wide lin3e768_choose lin3e769_width lin3e785_join lin3e786_test lin3e787_stop lin3e787_visit lin3e91_chain lin3e93_sweep lin3f01_site lin3f02_site lin3f07_class lin3f07_parent lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f28_entry lin3f29_class lin3f29_tail lin3f30_class lin3f30_ten lin3f31_ten lin3xs6_z_f31_ten lin3f34_entry lin3f40_gap lin3f40_pay lin3xs6_z_f40_pay lin3f44_endv lin3f45_class lin3f49_data lin3f49_tail lin3f58_rear lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f79_base lin3f80_f74_low lin3xs6_z_f80_f74_low lin3f81_top lin3xs6_z_f81_top lin3f83_kind lin3xs6_z_f83_kind lin3f84_kind lin3xs6_z_f84_kind lin3f85_top lin3xs6_z_f85_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3xs6_z_i30_top lin3r_rules lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_cap lin3v23_rowt lin3xs6_z_v23_rowt.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e41_tow lin3e91_chain lin3e107_cfold lin3e223_place lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3e93_sweep.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e787_visit lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e91_chain lin3e787_stop lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e107_cfold lin3f01_site lin3f02_site lin3e112_join lin3e112_cls lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e787_visit lin3e714_train lin3xs6_z_e714_train lin3e696_law lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e668_law lin3e93_sweep.
From L3 Require Import lin3e626_kind lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f29_tail lin3f30_ten lin3f34_entry lin3f31_ten lin3xs6_z_f31_ten lin3f49_tail lin3f49_data lin3e584_row lin3f30_class lin3e786_test lin3e787_stop lin3e705_end lin3e112_cls.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e768_choose lin3f58_rear lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3xs6_z_f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f49_data lin3f58_rear lin3f27_link lin3xs6_z_f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f31_ten lin3xs6_z_f31_ten lin3f85_top lin3xs6_z_f85_top lin3i30_top lin3xs6_z_i30_top lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3v23_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Section Low.
Variables lowa lowb : nat -> nat.
Definition low10R n hh cb := Nat.max (lowa n) (baseH n hh+cb+lowb n).
Definition endSizeR n hh rc cb (t:bool) u r z (kd:lin3e93_sweep.kd) (hd:nat) y :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let D:=dP (profile k (S z+(k-7-z))) in
 exists kind N,tailSet t u r k z kind N /\ lin3f83_kind.endKind kind 0 kd hd /\ low10R n hh cb+(3*D+9)+Pnx D+N+6<=y /\
  y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow (rearRows k z)+(6+3*D+Pnx D+12)+N+8.
Definition childHead n mode hh rc cb (mg3:Z) fr3 : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 forall U h a t g R Fb,
  tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rOK mg3 /\
   frontAt mg3 (Pnx P2) fr3 y e /\ low10R n hh cb<=y<=hi3 /\
   y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10 /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
Theorem child_frontR n mode hh rc cb mg3 fr3 fo U h a t g R Fb ws Rf :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 childHead n mode hh rc cb mg3 fr3 ->
 den U 0inf=den (rowsRuns ws Rf) 0inf ->
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo ->
 tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
 h=hh /\
 exists obj len e y,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den Rf 0inf) /\
  rOK (rowsMg mg3 ws) /\
  frontAt (rowsMg mg3 ws) (liftP (length ws) (Pnx P2)) fo y e /\
  low10R n hh cb<=y<=hi3+rowsGrow ws /\ y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws.
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO Td L6.
 destruct (Head U h a t g R Fb Td L6) as (Eh & e1 & y1 & o1 & l1 & Run1 & R3 & M1 & Y1 & Yu1 & I1).
 fold m' k q C P P2 m x T hi hi3 in Run1,M1,Y1,Yu1,I1.
 destruct (proj2 RO y1 e1 Y1 M1) as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
 split;[exact Eh|].
 exists (fun z:side=>o1 (o2 z)),(l1+l2),e2,y2.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite <-(D2 Rf),<-EU;exact I1|].
 split;[exact (proj1 RO R3)|]. split;[exact M2|]. split;[clear -Y1 W2;lia|clear -Yu1 W2;lia].
Qed.
Theorem child_blankR n mode hh rc cb mg3 fr3 fo U h a t g R Fb ws D w Tf fr10 bd yhi kind N :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 childHead n mode hh rc cb mg3 fr3 ->
 den U 0inf=den (rowsRuns ws (runsZ D w Tf)) 0inf ->
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo ->
 liftP (length ws) (Pnx P2)=D ->
 tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3+rowsGrow ws) fr10 bd yhi ->
 suffix kind N=den Tf 0inf ->
 looseK (fK fr10)=lin3e93_sweep.KE -> farOKd kind (looseK (fK fr10)) ->
 128<=N -> N+2<=PEof (Pnx D) -> yhi+N+5<=limit N ->
 tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
 h=hh /\
 exists obj len st r X kd hd y b,
  StepOKC (scE m' Fb) obj len st /\
  obj 0inf=incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf /\
  rOK r /\ (0<=X)%Z /\ margin r X kd hd y b st /\ low10R n hh cb+tenLow D w+Pnx D+N+6<=y /\
  y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws+(tenLen w+3*D+Pnx D+12)+N+8 /\ lin3f83_kind.endKind kind 0 kd hd /\
  (forall W G,lin3e93_sweep.Rep (scE m' Fb) W G -> (Z.of_nat len<=p4 (y+7)+6*p4 (PEof (Pnx D)))%Z).
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO LP TG Tail HK OK N128 NP Lim Td L6.
 destruct (child_frontR n mode hh rc cb mg3 fr3 fo U h a t g R Fb ws (runsZ D w Tf) Head EU RO Td L6)
   as (Eh & o1 & l1 & e & y & Run1 & I1 & R0 & M & Y10 & Yu10).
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
 split;[exact Eh|].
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
Definition childRowsR n z hh cb mg3 fr3 fo yhi : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (profile k (S z+(k-7-z))) in let ws:=rearRows k z in
 lin3e768_choose.extra k=false /\ rearNormal k z /\
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo /\
 liftP (length ws) (Pnx P2)=D /\
 forall w,tenFull k z (k-7-z) w ->
  tenShape w /\ exists bd,tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3+rowsGrow ws) F1 bd yhi.
Theorem child_endR n mode hh rc cb mg3 fr3 fo (t:bool) u r z yhi res R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 7<=k -> k mod 4=0 ->
 childHead n mode hh rc cb mg3 fr3 ->
 childRowsR n z hh cb mg3 fr3 fo yhi ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenSeenF k z R U ->
 c0 -[tm]->+ mid -> childSite n q (lastRear k U) mode mid ->
 (forall kd hd y len,endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (E & RN & RO & LP & TF) Lim Stb (w0 & w & EU & ER & Ex) Reach End Lo.
 destruct (returned_flags k E) as (TS & BC & RC).
 rewrite (short_is_rear _ _ _ _ TS BC),ER,<-(short_is_rear _ _ _ _ TS BC) in EU.
 rewrite (rear_rows k z w R RC RN) in EU.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z+(k-7-z)))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 assert (EU2:den U 0inf=den (rowsRuns (rearRows k z) (runsZ (dP (profile k (S z+(k-7-z)))) w R)) 0inf) by (rewrite EU;reflexivity).
 destruct (child_blankR n mode hh rc cb mg3 fr3 fo U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) (rearRows k z) _ w R F1 bd yhi kind N
   Head EU2 RO LP TG Sf eq_refl OK ltac:(unfold Ct,Pnx in B1;lia) ltac:(fold k Ct;unfold PEof;lia) ltac:(lia) Td L6)
   as (Eh & obj & len & st & r' & X' & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & Su & EK & LB).
 assert (Hy:endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len).
 { destruct TSh as (gs0 & yy & gg & rest & Ew & Lg). rewrite Ew in Sz,Su. cbn [tenLow tenLen] in Sz,Su.
   rewrite Lg in Su.
   pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
   split;[exists kind,N;split;[exact TSet|];split;[exact EK|];split;[exact Sz|exact Su]|exact (LB _ _ HRp)]. }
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
Definition childSizeR n z hh rc cb (kd:lin3e93_sweep.kd) (hd y len:nat) : Prop :=
 exists t u r,WkI n z t u /\ endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len.
Definition childOutR n z hh rc cb res (dst:Q*tape) : Prop := endStateM (S n) (childSizeR n z hh rc cb) res dst.
Theorem child_stepR n0 z mode hh rc cb mg3 fr3 fo yhi res (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 chooseStop k q=mode -> lin3f01_site.tailGuard n q mode ->
 childHead n mode hh rc cb mg3 fr3 ->
 childRowsR n z hh cb mg3 fr3 fo yhi ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 (forall t u r kd hd y len,WkI n z t u -> endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
   3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ childOutR n z hh rc cb res dst.
Proof.
 intros n k q Ct Ek K4 Z1 EP S2 RC Cs Guard Head Rows Lim Lo Start Nx.
 assert (K7:7<=k) by lia.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_to_site_v n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Guard':lin3f01_site.tailGuard n (lastTurn (level n)) (chooseStop (level n) (lastTurn (level n)))).
   { fold k q. rewrite Cs. exact Guard. }
   destruct (lin3f02_site.site_child n U edge K7 K4 Guard' Site) as (dst0 & Run & End).
   fold k q in End. rewrite Cs in End.
   destruct (lin3f49_tail.short_v k b v _ z Inner R U ltac:(discriminate) Data) as (_ & Stb & Seen).
   destruct (child_endR n mode hh rc cb mg3 fr3 fo b v _ z yhi res R U dst0 K7 K4 Head Rows Lim Stb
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
   assert (Guard':lin3f01_site.tailGuard n (lastTurn (level n)) (chooseStop (level n) (lastTurn (level n)))).
   { fold k q. rewrite Cs. exact Guard. }
   destruct (lin3f02_site.site_child n U edge K7 K4 Guard' Site) as (dst0 & Run & End).
   fold k q in End. rewrite Cs in End.
   destruct (lin3i14_f49_tail.short_v k true u _ z Inner R U ltac:(discriminate) Data)
     as (_ & Stb & (w & w' & EU & ER & _ & Ex)).
   pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Ek Stb) as St0.
   assert (WI:WkI n z true (S u)) by (right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]).
   destruct (child_endR n mode hh rc cb mg3 fr3 fo true (S u) _ z yhi res R U dst0 K7 K4 Head Rows Lim St0
     (ex_intro _ w (ex_intro _ w' (conj EU (conj ER Ex))))
     (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo true (S u) _ kd hd y len WI H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists true,(S u),_. exact (conj WI (conj H1 H2)).
Qed.
Lemma rows_yhiR n z hh cb mg3 fr3 fo yhi :
 childRowsR n z hh cb mg3 fr3 fo yhi -> childRowsR n z hh cb mg3 fr3 fo (lin3v22_cap.yhiOf n z).
Proof.
 unfold childRowsR. cbv zeta. intros (E & RN & RO & LP & TF).
 split;[exact E|]. split;[exact RN|]. split;[exact RO|]. split;[exact LP|].
 intros w Ex. destruct (TF w Ex) as (TS & bd & TG). split;[exact TS|]. exists bd.
 destruct TS as (gs0 & yy & gg & rest & Ew & Lg).
 destruct TG as (gs & G & oa & ob & u & Ew2 & R0 & R3 & L & Lo & Rm & Lr & Hi1 & Hi2 & Yh & Tg & Bg & Fr & Nv & Band & Dg).
 assert (LG:length gs<=6).
 { rewrite Ew in Ew2. injection Ew2 as E1 _ _ _. rewrite E1,List.length_app in Lg. cbn in Lg. lia. }
 exists gs,G,oa,ob,u.
 split;[exact Ew2|]. split;[exact R0|]. split;[exact R3|]. split;[exact L|]. split;[exact Lo|]. split;[exact Rm|].
 split;[exact Lr|]. split;[exact Hi1|]. split;[exact Hi2|].
 split;[unfold lin3v22_cap.yhiOf;cbv zeta;clear -LG;lia|].
 split;[exact Tg|]. split;[exact Bg|]. split;[exact Fr|]. split;[exact Nv|]. split;[exact Band|exact Dg].
Qed.
End Low.
