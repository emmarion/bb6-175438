(* lin3xy6_step, by hand (stage lin3xy6; the text of lin3ya4_car0.frontS .. slack_step): THE CHILD STEP WITH THE ROWS AS MAPS OF RUNS.
   B0 = the rows the entry passes (lin3xv4_entry.PassL), B = the rows the child walks (lin3xy6_walk.link, any one-row states inside), ex = the costs of the extra turns in them, at most a sixteenth of the exit size:
   the step ends as the old one with a larger rc, rcX (lin3xy6_size has the end's facts for that).  Nothing is asked of row three.
   RowsB : the rows' premise;   CrossB : lin3ya4_car0.CrossG for maps;   step_B : the child step.   lin3ya4_car0.RowsS / slack_step are the case B = rowsRuns ws, ex = 0.
   No level cap; no level, no step bound. *)
From L3 Require lin3xy6_olds lin3xu0_level lin3f59_rows lin3xy6_walk lin3xy6_size lin3ya4_car0 lin3xv4_entry lin3z07_rows22 lin3e684_depth lin3f63_eight lin3v22_rows lin3f49_tail lin3e38_lvl lin3e714_train.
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
(* the cap with the costs of the extra turns *)
Definition yhiO n z ex : nat := let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in let D:=dP (lin3e584_row.profile k (S z+(k-7-z))) in hi3+lin3xy6_olds.olds k z+6+3*D+Pnx D+13+ex.
Lemma cap_room n z ex : let k:=level n in let D:=dP (lin3e584_row.profile k (S z+(k-7-z))) in let Ct:=Pnx D in k=z+7 -> 16*ex<=D ->
 yhiO n z ex+2*Ct+4<=lin3e714_train.limit (S Ct).
Proof.
 intros k D Ct K Ex. pose proof (lin3xy6_olds.old_limit n z K) as RL. cbv zeta in RL. fold k in RL.
 assert (E0:S z+(k-7-z)=S z) by lia. unfold Ct,D in *. unfold yhiO. cbv zeta. fold k. rewrite E0 in *. set (T:=dP (lin3e584_row.profile k (S z))) in *.
 assert (P3D:Pnx (lin3e38_lvl.PL k 3)<=T).
 { unfold T. rewrite lin3e684_depth.price_at. change (Pnx (lin3e38_lvl.PL k 3)) with (lin3e38_lvl.PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply lin3v22_rows.le_liftP. }
 assert (L2:lin3e714_train.limit (lin3e38_lvl.PL k 3)+16*T<=lin3e714_train.limit (S (Pnx T))).
 { unfold lin3e714_train.limit. rewrite !Nat.pow_2_r. unfold Pnx in *. clear -P3D. nia. }
 assert (T128:128<=T) by (destruct (lin3f59_rows.origin_basic k z ltac:(lia) ltac:(lia)) as (_ & _ & L & _);exact L).
 unfold Pnx in *. clear -RL L2 Ex T128. lia.
Qed.
(* what the end's own rows (rearRows) are short of the walked ones goes to rc *)
Definition rcX k z rc ex : nat := rc+(lin3xy6_olds.olds k z+ex-rowsGrow (rearRows k z)).
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3xs6_z_v23_chain.low10R lowa lowb).
Local Notation endSizeR := (lin3xs6_z_v23_chain.endSizeR lowa lowb).
Local Notation childOutR := (lin3xs6_z_v23_chain.childOutR lowa lowb).
Definition RowsB (sl ex:nat) n z hh cb mg3 fr3 mgo gB (B:list run->list run) : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (lin3e584_row.profile k (S z+(k-7-z))) in
 sl<=hi3 /\ (rOK mg3 -> rOK mgo) /\
 lin3xy6_walk.link mg3 mgo (Pnx P2) D fr3 F1 (low10R n hh cb) (hi3-sl) gB B /\ gB<=lin3xy6_olds.olds k z+sl+ex /\
 forall w,tenFull k z (k-7-z) w ->
  tenShape w /\ exists bd,lin3xs6_z_f31_ten.tenGuard1 mgo D F1 w (low10R n hh cb) (hi3-sl+gB) F1 bd (yhiO n z ex).
Theorem front_B sl n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb mgo Do gB B Rf :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 lin3ya4_car0.HeadS lowa lowb sl n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (B Rf) 0inf ->
 lin3xy6_walk.link mg3 mgo (Pnx P2) Do fr3 fo (low10R n hh cb) (hi3-sl) gB B -> (rOK mg3 -> rOK mgo) ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len e y,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den Rf 0inf) /\
  rOK mgo /\
  frontAt mgo (Do) fo y e /\
  low10R n hh cb<=y<=hi3-sl+gB /\ y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+gB.
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO RK Td L6.
 destruct (Head U h a t g R Fb Td L6) as (e1 & y1 & o1 & l1 & Run1 & R3 & M1 & Y1 & Yu1 & I1).
 fold m' k q C P P2 m x T hi hi3 in Run1,M1,Y1,Yu1,I1.
 destruct (RO y1 e1 Y1 M1) as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
 exists (fun z:side=>o1 (o2 z)),(l1+l2),e2,y2.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite <-(D2 Rf),<-EU;exact I1|].
 split;[exact (RK R3)|]. split;[exact M2|]. split;[clear -Y1 W2;lia|clear -Yu1 W2;lia].
Qed.
Theorem blank_B sl n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb mgo gB B D w Tf fr10 bd yhi kind N :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 lin3ya4_car0.HeadS lowa lowb sl n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (B (runsZ D w Tf)) 0inf ->
 lin3xy6_walk.link mg3 mgo (Pnx P2) D fr3 fo (low10R n hh cb) (hi3-sl) gB B -> (rOK mg3 -> rOK mgo) ->

 tenGuard1 mgo D fo w (low10R n hh cb) (hi3-sl+gB) fr10 bd yhi ->
 suffix kind N=den Tf 0inf ->
 looseK (fK fr10)=lin3e93_sweep.KE -> farOKd kind (looseK (fK fr10)) ->
 128<=N -> N+2<=PEof (Pnx D) -> yhi+N+5<=limit N ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len st r X kd hd y b,
  StepOKC (scE m' Fb) obj len st /\
  obj 0inf=incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf /\
  rOK r /\ (0<=X)%Z /\ margin r X kd hd y b st /\ low10R n hh cb+tenLow D w+Pnx D+N+6<=y /\
  y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+gB+(tenLen w+3*D+Pnx D+12)+N+8 /\ lin3f83_kind.endKind kind 0 kd hd /\
  (forall W G,lin3e93_sweep.Rep (scE m' Fb) W G -> (Z.of_nat len<=p4 (y+7)+6*p4 (PEof (Pnx D)))%Z).
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO RK TG Tail HK OK N128 NP Lim Td L6.
 destruct (front_B sl n TD hh rc cb mg3 fr3 fo U h a t g R Fb mgo D gB B (runsZ D w Tf) Head EU RO RK Td L6)
   as (o1 & l1 & e & y & Run1 & I1 & R0 & M & Y10 & Yu10).
 fold m' k q C P P2 m x T hi hi3 in Run1,I1,R0,M,Y10,Yu10.
 assert (L64:64<=low10R n hh cb).
 { destruct TG as (?&?&?&?&?&_&_&_&_&H&_). exact H. }
 destruct (lin3xs6_z_f80_f74_low.ten_link2 _ D _ w (low10R n hh cb) (hi3-sl+gB) fr10 bd yhi y e TG Y10 M)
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
Theorem end_B sl n (TD:tailRel) hh rc cb mg3 fr3 ex mgo gB B (t:bool) u r z res w R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 7<=k -> k mod 4=0 ->
 lin3ya4_car0.HeadS lowa lowb sl n TD hh rc cb mg3 fr3 ->
 RowsB sl ex n z hh cb mg3 fr3 mgo gB B ->
 yhiO n z ex+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenFull k z (k-7-z) w -> U=B (runsZ (dP (lin3e584_row.profile k (S z+(k-7-z)))) w R) ->
 c0 -[tm]->+ mid -> lin3w37_stop.childSiteX n TD U mid ->
 (forall kd hd y len,endSizeR n hh (rcX (level n) z rc ex) cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh (rcX (level n) z rc ex) cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (Sl & RK & RO & GR & TF) Lim Stb Ex EU Reach End Lo.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z+(k-7-z)))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 assert (EU2:den U 0inf=den (B (runsZ (dP (profile k (S z+(k-7-z)))) w R)) 0inf) by (rewrite EU;reflexivity).
 destruct (blank_B sl n TD hh rc cb mg3 fr3 F1 U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) mgo gB B _ w R F1 bd (yhiO n z ex) kind N
   Head EU2 RO RK TG Sf eq_refl OK ltac:(unfold Ct,Pnx in B1;lia) ltac:(fold k Ct;unfold PEof;lia) ltac:(lia) Td L6)
   as (obj & len & st & r' & X' & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & Su & EK & LB).
 assert (Hy:endSizeR n hh (rcX (level n) z rc ex) cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len).
 { destruct TSh as (gs0 & yy & gg & rest & Ew & Lg). rewrite Ew in Sz,Su. cbn [tenLow tenLen] in Sz,Su.
   rewrite Lg in Su.
   pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
   split;[exists kind,N;split;[exact TSet|];split;[exact EK|];split;[exact Sz|fold k in Su,GR;unfold rcX;cbv zeta;fold k;clear -Su GR;lia]|exact (LB _ _ HRp)]. }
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
(* from beforeTwo over the rows the entry gives to the child's site over the rows the child walks *)
Definition CrossB n (TD:tailRel) (B0 B:list run->list run) : Prop := forall X c,lin3e729_inner.beforeTwo n (B0 X) c -> exists dst,c -[tm]->+ dst /\ childSiteX n TD (B X) dst.
(* lin3ya4_gen.kid_two with the rows a map *)
Theorem two_B n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> forall (tl:list run->list run) (src:Q*tape),lin3xv4_entry.PassL n0 z tl -> nextAt n0 z false (Wk n z) src ->
 exists mid t u r w R,src -[tm]->+ mid /\ lin3e729_inner.beforeTwo n (tl (runsZ (dP (lin3e584_row.profile k (S z))) w R)) mid /\
  lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\ lin3v17_cstep.WkI n z t u.
Proof.
 intros n k Kz Z1 tl src Ps Nx. assert (E0k:level n-7-z=0) by (fold k;lia).
 destruct Nx as [(b & v & T0 & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]). rewrite Zo in W.
   destruct (lin3f49_tail.history_v n b v _ _ z Inner src W ltac:(discriminate)) as (_ & c & P0 & Ten). rewrite E0k in Ten.
   destruct Ten as (s & p & rho & v' & R & w & Lo & Pay & Rear & C & H & Data). destruct Data as ((w0 & E0 & _ & Full) & St). rewrite E0k in E0,Full.
   pose proof (lin3xu8_pre.same_tail8 k z w w0 R E0) as Ew. rewrite Nat.add_0_r in C.
   destruct (Ps _ c (lin3ya8_z_xu8_entry.ten_state n0 z Kz Z1 w R c C)) as (d2 & Run & At).
   exists d2,b,v. do 3 eexists. split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|]. split;[fold k in Ew;rewrite <-Ew;exact At|]. split;[exact Full|]. split;[exact St|exact (or_introl Bv)].
 - assert (Af:lin3e690_price.affordable k z true u) by (destruct W as (_ & Bd');cbn [lin3i14_e756_wide.band] in Bd';exact (proj1 (proj2 (proj2 Bd')))).
   pose proof (lin3i30_ice.ice_positive _ _ _ _ _ _ W) as U1.
   destruct (lin3i14_f49_tail.history_v n true u _ _ z Inner src W ltac:(discriminate)) as (_ & c & P0 & Ten). rewrite E0k in Ten.
   destruct Ten as (s & p & rho & v' & R & w & Lo & Pay & Rear & C & H & Data). destruct Data as ((w0 & E0 & _ & Full) & St). rewrite E0k in E0,Full.
   pose proof (lin3xu8_pre.same_tail8 k z w w0 R E0) as Ew. rewrite Nat.add_0_r in C.
   destruct (Ps _ c (lin3ya8_z_xu8_entry.ten_state n0 z Kz Z1 w R c C)) as (d2 & Run & At).
   exists d2,true,(S u). do 3 eexists. split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|]. split;[fold k in Ew;rewrite <-Ew;exact At|]. split;[exact Full|].
   split;[exact (lin3i30_ice.ice_stable_orig u _ k z R U1 Kz St)|]. right. split;[reflexivity|]. exists u. exact (conj eq_refl Af).
Qed.
Theorem step_B la lb sl ex n0 z (TD:tailRel) hh rc cb mg3 fr3 mgo gB B0 B (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 -> CrossB n TD B0 B ->
 forall e,ex<=e -> lin3xu0_level.cost k 2 true<=e -> 16*e<=dP (lin3e584_row.profile k (S z)) -> lin3ya4_car0.HeadS la lb sl n TD hh rc cb mg3 fr3 -> RowsB la lb sl ex n z hh cb mg3 fr3 mgo gB B -> lin3xv4_entry.PassL n0 z B0 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR la lb n z hh (rcX (level n) z rc ex) cb (lin3v19_floor.resOf n) dst /\ lin3v23_low.handOKR la lb n z hh (rcX (level n) z rc ex) cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh Site e Xe Ce Ee Head Rows Ps Start Nx. assert (K7:7<=k) by lia. assert (E0k:k-7-z=0) by lia.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 assert (Ex:16*ex<=dP (lin3e584_row.profile k (S z))) by (clear -Xe Ee;lia).
 assert (Rx:rowsGrow (rearRows k z)+rcX k z rc ex<=lin3xy6_olds.olds k z+6*P+18+e) by (pose proof (lin3xy6_olds.rear_le n z Ek) as RL;fold k in RL;unfold rcX;clear -RL Rc Xe Ce;lia).
 destruct (lin3v23_size.child_floor_stepR la lb n z hh (rcX (level n) z rc ex) cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (cap_room n z ex Ek ltac:(fold k;rewrite E0k,Nat.add_0_r;exact Ex)) as Lim.
 destruct (two_B n0 z Ek Z1 B0 src Ps Nx) as (mid & t & u & r & w & R & R1 & Bt & Full & Stb & WI).
 destruct (Site _ mid Bt) as (dst0 & R2 & End).
 destruct (end_B la lb sl n TD hh rc cb mg3 fr3 ex mgo gB B t u r z (lin3v19_floor.resOf n) w R _ dst0 K7 K4 Head Rows Lim Stb
  ltac:(fold k;rewrite E0k;exact Full) ltac:(fold k;rewrite E0k,Nat.add_0_r;reflexivity) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ R1 R2)) End (fun kd hd y len H=>Lo t u r kd hd y len WI H)) as (dst & R3 & _ & Fin).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 R3))|]. split.
 - refine (lin3xs6_z_i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). eexists t,u,_. exact (conj WI (conj H1 H2)).
 - split;[exact Band|]. split.
   + exact (lin3xy6_size.facts_more la lb n z hh (rcX (level n) z rc ex) cb e Ek Ev Hh C0 Rx Ee).
   + intros kd hd y len H. exact (lin3xy6_size.win_more la lb n z hh (rcX (level n) z rc ex) cb e kd hd y len Ek Ev Hh C0 Rx Ee H).
Qed.
