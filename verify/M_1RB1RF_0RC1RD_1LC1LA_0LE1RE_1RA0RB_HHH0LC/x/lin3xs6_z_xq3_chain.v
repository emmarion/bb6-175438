(* lin3xs6_z_xq3_chain: lin3xq3_chain WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xq3_chain. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_face lin3xs6_z_xi2_face lin3xi2_seed lin3xi2_spent lin3xs6_z_xi2_spent lin3xq3_rows lin3xs6_z_xq3_rows lin3xq3_bottom lin3xs6_z_xq3_bottom lin3xq3_root lin3xs6_z_xq3_root lin3w37_chain lin3xs6_z_w37_chain lin3v23_unpaid lin3xs6_z_v23_unpaid lin3v23_rows lin3xs6_z_v23_rows lin3e787_seed lin3e695_law.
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
From L3 Require Import lin3xq3_chain.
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
Theorem child_bottomB n (TD:tailRel) hh c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let rc:=3*P+7 in
 7<=k -> 33<=c0<=4*PK k+9 -> lin3xs6_z_xq3_bottom.childStopB n TD hh c0 -> lin3e695_law.rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 TD U h a t g R -> (L6K k<=g)%N ->
 C<q /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2 /\ baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den U 0inf).
Proof.
 intros m' k q C P rc K7 C0 Pass First C12 Ph Cq3 Td Pay. assert (Rc:2*P+6<=rc<=3*P+7) by (unfold rc;lia).
 destruct (lin3xi2_seed.seedB k U) as [[u m] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m base Seed Td Pay) as (Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold m' k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft m' hh) in *.
 pose proof (turns_small n hh) as U1. fold m' k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 unfold lin3xi2_seed.seedB in Seed. cbv zeta in Seed. fold k C in Seed.
 destruct (lin3e787_seed.first_dec k C) as [X|NF];[|contradiction].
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
 assert (Y4:Pnx P+36<=y).
 { assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia). clear -Low2 E4 EP F1 C0. unfold Pnx. lia. }
 destruct (lin3xs6_z_xq3_root.third_bottomB 19 (p4 P) k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) K7 C12 Ph Y4 Yhi Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 fold C P in Mg,I2. change (19+2)%Z with 21%Z in Mg. replace (y+3*P+7) with (y+rc) in Mg by (unfold rc;lia).
 split;[exact Lt|].
 exists e2,(y+rc). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Mg|].
 split;[split;[clear -Ylo Yhi Rc;lia|unfold baseH;fold k q C P m' uu;clear -Low Up;lia]|]. rewrite I,I2. reflexivity.
Qed.
Local Opaque rearAfter horizonX.
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3xs6_z_v23_chain.low10R lowa lowb).
Local Notation endSizeR := (lin3xs6_z_v23_chain.endSizeR lowa lowb).
Definition frontP n z (TD:tailRel) hh rc cb (mg3:Z) ws fo : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 forall U h a t g R Fb Rf,U=rowsRuns (lin3xi2_face.rowsZ k z) Rf -> TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len e y,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den Rf 0inf) /\
  rOK (rowsMg mg3 ws) /\
  frontAt (rowsMg mg3 ws) (liftP (length ws) (Pnx P2)) fo y e /\
  low10R n hh cb<=y<=hi3+rowsGrow ws /\ y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow ws.
Theorem child_blankB n z (TD:tailRel) hh rc cb mg3 fo U h a t g R Fb ws D w Tf fr10 bd yhi kind N :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 frontP n z TD hh rc cb mg3 ws fo ->
 U=rowsRuns (lin3xi2_face.rowsZ k z) (runsZ D w Tf) ->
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
 intros m' k q C P P2 m x T hi hi3 Head EU LP TG Tail HK OK N128 NP Lim Td L6.
 destruct (Head U h a t g R Fb (runsZ D w Tf) EU Td L6)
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
Theorem child_endB n (TD:tailRel) hh rc cb mg3 fr3 fo ws (t:bool) u r z yhi res w R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 7<=k -> k mod 4=0 ->
 frontP n z TD hh rc cb mg3 ws fo ->
 lin3xs6_z_w37_chain.childRowsW lowa lowb n z hh cb mg3 fr3 fo yhi ws ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenFull k z (k-7-z) w -> U=rowsRuns (lin3xi2_face.rowsZ k z) (runsZ (dP (profile k (S z+(k-7-z)))) w R) ->
 c0 -[tm]->+ mid -> lin3xq3_bottom.childSiteB n TD U mid ->
 (forall kd hd y len,endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (E & RN & RO & LP & GR & TF) Lim Stb Ex EU2 Reach End Lo.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z+(k-7-z)))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 destruct (child_blankB n z TD hh rc cb mg3 fo U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) ws _ w R F1 bd yhi kind N
   Head EU2 LP TG Sf eq_refl OK ltac:(unfold Ct,Pnx in B1;lia) ltac:(fold k Ct;unfold PEof;lia) ltac:(lia) Td L6)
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
End Low.
Theorem front_kid n z (TD:tailRel) hh cb :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 k=z+7 -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 2*hh<=8*q+42 ->
 lin3xs6_z_xq3_bottom.childStopB n TD hh cb -> lin3e695_law.rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 lin3xi2_spent.zeroTwo k -> horizonX k+4<=finalCall C -> lin3xq3_rows.thirdUp k -> lin3v23_rows.childDec4 n z FE ->
 frontP lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z TD hh (3*P+7) cb 22 (rearRows k z) (lin3v23_rowt.rowsFront4 FE (rearRows k z)).
Proof.
 intros k q C P Kz Zc C0 Hh Stop First C12 M3 Cq3 Sp T4 Tu Dec. assert (K:7<=k) by lia.
 unfold frontP. cbv zeta. fold k q C P. intros U h a t g R Fb Rf EU Td L6.
 destruct (child_bottomB n TD hh cb U h a t g R Fb K C0 Stop First C12 M3 Cq3 Td L6) as (Lt & e & y & o1 & l1 & Run1 & Mg & ((Ylo & Yhi) & Yc & Yu) & I).
 cbv zeta in Mg,Ylo,Yhi,Yc,Yu. fold k P in Mg,Ylo,Yhi,Yc,Yu,I. fold k in Run1.
 pose proof (lin3v23_low.low_floorR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh cb Kz Hh) as LF. cbv zeta in LF. fold k in LF.
 assert (Low:lin3xs6_z_v23_chain.low10R lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n hh cb<=y).
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_unpaid.lowaU,lin3v23_unpaid.lowbU. cbv zeta. fold k P. apply Nat.max_lub;[clear;lia|clear - Yc;lia]. }
 pose proof (Nat.le_trans _ _ _ LF Low) as YD.
 destruct (lin3xs6_z_xq3_rows.front_rowsZ n z y e Kz Zc Sp T4 Tu Dec (conj Ylo Yhi) YD Mg)
   as (o2 & l2 & e2 & y2 & Run2 & Rm & M2 & W2 & D2).
 cbv zeta in W2,M2,Rm,D2. fold k in W2,M2,Rm,D2. fold P in W2,M2. fold C in W2.
 exists (fun v:side=>o1 (o2 v)),(l1+l2),e2,y2.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite I,EU,(D2 Rf);reflexivity|]. split;[exact Rm|]. split;[exact M2|].
 split;[clear - W2 Low Yhi;lia|clear - W2 Yu;lia].
Qed.
