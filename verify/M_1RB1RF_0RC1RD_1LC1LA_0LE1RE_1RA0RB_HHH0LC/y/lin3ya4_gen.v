(* lin3ya4_gen, by hand (stage lin3ya4): THE CHILD'S OWN two_gen (lin3xu8's Pass form of the arrival) and ONE CHILD STEP for every root, over ANY rows list that passes.
   kid_two : Pass tl -> the entry reaches beforeTwo over rowsRuns tl X, with the facts the child's walk reads from the top part (tenFull, stableTail, WkI).
   SiteG : from beforeTwo to the child's site, whatever the root: site_plain (rootCase), site_occ (enterOcc), site_miss (the shorter child behind the root).
   RowsG : lin3xs6_z_w37_chain.childRowsW WITHOUT its clause "the rows are the quiet ones of the profile".
   child_endG : child_endX for a rear given as rowsRuns ws.   gen_step : the child step.   No cap; no level; no step bound. *)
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
From L3 Require lin3xs6_z_w37_chain lin3ya8_z_xu8_entry lin3xu8_pre lin3w43_face lin3x05_site lin3ex4_ostop lin3xe4_child lin3xe4_site lin3xe4_law lin3v23_size lin3v22_cap lin3v19_floor lin3z07_cap lin3w56_size lin3v23_low lin3i14_f49_tail lin3i14_e756_wide lin3i30_ice lin3e769_width lin3e690_price lin3e786_fields lin3e696_law lin3e729_inner lin3i22_rear lin3v05_end lin3xs6_z_v23_chain lin3xs6_z_v23_rowt lin3f01_site lin3e787_site.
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
Definition RowsG n z hh cb mg3 fr3 fo yhi (ws:list rowD) : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (lin3e584_row.profile k (S z+(k-7-z))) in
 lin3e768_choose.extra k=false /\
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo /\
 liftP (length ws) (Pnx P2)=D /\ rowsGrow ws<=rowsGrow (rearRows k z) /\
 forall w,tenFull k z (k-7-z) w ->
  tenShape w /\ exists bd,lin3xs6_z_f31_ten.tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3+rowsGrow ws) F1 bd yhi.
Lemma quiet_rows n z hh cb mg3 fr3 fo yhi ws : lin3xs6_z_w37_chain.childRowsW lowa lowb n z hh cb mg3 fr3 fo yhi ws -> RowsG n z hh cb mg3 fr3 fo yhi ws.
Proof. intros (E & _ & RO & LP & GR & TF). exact (conj E (conj RO (conj LP (conj GR TF)))). Qed.
Lemma rows_yhiG n z hh cb mg3 fr3 fo yhi ws :
 RowsG n z hh cb mg3 fr3 fo yhi ws -> RowsG n z hh cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) ws.
Proof.
 unfold RowsG. cbv zeta. intros (E & RO & LP & GR & TF).
 split;[exact E|]. split;[exact RO|]. split;[exact LP|]. split;[exact GR|].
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
Theorem child_endG n (TD:tailRel) hh rc cb mg3 fr3 fo ws (t:bool) u r z yhi res w R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 7<=k -> k mod 4=0 ->
 childHeadX lowa lowb n TD hh rc cb mg3 fr3 ->
 RowsG n z hh cb mg3 fr3 fo yhi ws ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenFull k z (k-7-z) w -> U=rowsRuns ws (runsZ (dP (lin3e584_row.profile k (S z+(k-7-z)))) w R) ->
 c0 -[tm]->+ mid -> lin3w37_stop.childSiteX n TD U mid ->
 (forall kd hd y len,endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (E & RO & LP & GR & TF) Lim Stb Ex EU Reach End Lo.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z+(k-7-z)))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 assert (EU2:den U 0inf=den (rowsRuns ws (runsZ (dP (profile k (S z+(k-7-z)))) w R)) 0inf) by (rewrite EU;reflexivity).
 destruct (lin3xs6_z_w37_chain.child_blankX lowa lowb n TD hh rc cb mg3 fr3 fo U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) ws _ w R F1 bd yhi kind N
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
End Low.
Definition SiteG n (TD:tailRel) : Prop := forall U c,lin3e729_inner.beforeTwo n U c -> exists dst,c -[tm]->+ dst /\ childSiteX n TD U dst.
Theorem site_plain n (TD:tailRel) : let k:=level n in 7<=k -> lin3e786_test.secondOK k=true -> lin3e696_law.rootCase k (rootDate k) -> lin3w37_stop.siteLawX n TD -> SiteG n TD.
Proof.
 intros k K S2 RC Law U c B. destruct (lin3e786_fields.to_root n U c K (proj1 (lin3e786_test.second_decides k K) S2) B) as (root & P & At).
 destruct (lin3e787_site.root_site n U root K RC At) as (edge & Go & Site). destruct (Law U edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
Theorem site_occ n (TD:tailRel) : let k:=level n in 7<=k -> lin3e786_test.secondOK k=true -> lin3w43_face.enterOcc n -> lin3ex4_ostop.siteLawOX n TD -> SiteG n TD.
Proof.
 intros k K S2 En Law U c B. destruct (lin3e786_fields.to_root n U c K (proj1 (lin3e786_test.second_decides k K) S2) B) as (root & P & At).
 destruct (En U root At) as (edge & Go & Site). destruct (Law U edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
Theorem site_miss (BU:list run->list run) n mode : let k:=level n in 7<=k -> lin3e786_test.secondOK k=true -> rootDate k mod 2=1 -> lin3xe4_child.rootLaw BU n -> lin3xe4_law.siteLawM n mode ->
 SiteG n (fun U h a t g R => lin3f01_site.tailData n (lastTurn (level n)) (lin3xe4_site.missRear (level n) (BU U)) mode h a t g R).
Proof.
 intros k K S2 Od Ro Law U c B. destruct (lin3e786_fields.to_root n U c K (proj1 (lin3e786_test.second_decides k K) S2) B) as (root & P & At).
 destruct (Ro U root At) as (kept & Go & At1). destruct (lin3xe4_site.miss_site n (BU U) kept K Od At1) as (edge & Go2 & Site). destruct (Law (BU U) edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Go2) Run) End).
Qed.
Theorem kid_two n0 z tl (src:Q*tape) : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> lin3ya8_z_xu8_entry.Pass n0 z tl -> nextAt n0 z false (Wk n z) src ->
 exists mid t u r w R,src -[tm]->+ mid /\ lin3e729_inner.beforeTwo n (rowsRuns tl (runsZ (dP (lin3e584_row.profile k (S z))) w R)) mid /\
  lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\ lin3v17_cstep.WkI n z t u.
Proof.
 intros n k Kz Z1 Ps Nx. assert (E0k:level n-7-z=0) by (fold k;lia).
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
Theorem gen_step la lb n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 -> SiteG n TD ->
 childHeadX la lb n TD hh rc cb mg3 fr3 -> RowsG la lb n z hh cb mg3 fr3 fo yhi ws -> lin3ya8_z_xu8_entry.Pass n0 z ws ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR la lb n z hh rc cb (lin3v19_floor.resOf n) dst /\ lin3v23_low.handOKR la lb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh Site Head Rows Ps Start Nx. assert (K7:7<=k) by lia. assert (E0k:k-7-z=0) by lia.
 destruct (lin3f02_site.four_single n K4) as (Ev & _). pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR la lb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (rows_yhiG la lb n z hh cb mg3 fr3 fo yhi ws Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (kid_two n0 z ws src Ek Z1 Ps Nx) as (mid & t & u & r & w & R & R1 & Bt & Full & Stb & WI).
 destruct (Site _ mid Bt) as (dst0 & R2 & End).
 destruct (child_endG la lb n TD hh rc cb mg3 fr3 fo ws t u r z (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) w R _ dst0 K7 K4 Head Rows2 Lim Stb
  ltac:(fold k;rewrite E0k;exact Full) ltac:(fold k;rewrite E0k,Nat.add_0_r;reflexivity) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ R1 R2)) End (fun kd hd y len H=>Lo t u r kd hd y len WI H)) as (dst & R3 & _ & Fin).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 R3))|]. split.
 - refine (lin3xs6_z_i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). eexists t,u,_. exact (conj WI (conj H1 H2)).
 - split;[exact Band|]. split.
   + exact (lin3w56_size.hand_factsR6 la lb n z hh rc cb Ek Ev E Hh C0 Rc).
   + intros kd hd y len H. exact (lin3w56_size.hand_winR6 la lb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
