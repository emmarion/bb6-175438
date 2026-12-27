(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget
 e307_to_xi2_seed e30_to_e40_chk e319_to_zh1_entry e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e450_to_xi2_site
 e457_to_i08_pass e499_to_e512_hit e565_to_exv_law e56_to_e57_ev e585_to_e684_depth e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit
 e674_to_i47_put e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e74_to_e84_seq
 e756_to_i22_rear e764_to_xy4_read e772_to_xu8_three e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj ex7_to_ya4_car2 exv_to_yb1_paid
 f17_to_h93_rows i03_to_zf0_contact i04_to_v06_grow i12_to_w12_guards i47_to_v14_pinchs v14_to_v15_turn v15_to_x01_empty w12_to_w14_rootg
 xi2_to_xt2_prod xs7_to_xw4_visit xv4_to_ya4_high0 xy4_to_ze1_read xy4_to_zh5_dates xz1_to_zf0_level zh6_to_zh8_top.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zh9_level.
(* Level 6 as a step: arrival (lin3zh3_start) x contact row (lin3zh6_ten) x rows 49 (tie) and 207 (paid) x empty root (844) x MergeTwo full stop (867) x exit (lin3zh8_top).
     The general step (lin3ze1_level.level_of) speaks of z with k = z+7; level 6 has one row less, so this is its one instance below, with the numbers put in. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e221_loop lin3e35_kap lin3e38_lvl lin3e570_row lin3e584_row lin3e93_sweep
 lin3e223_place lin3e699_guard lin3e671_law lin3e83_law lin3e27_geo.
Local Opaque rootDate lastTurn P0K p4 lin3e714_train.limit profile lin3e584_plan.amount lin3e570_row.rowPrice lin3e659_bound.wideMarker
 lin3e573_order.valueAt.
Section Six.
Variable n0:nat.
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Hypothesis K6 : k=6.
Lemma ge6 : 6<=k. Proof. rewrite K6. exact (le_n _). Qed.
Lemma root6 : C=844. Proof. rewrite K6. exact (proj1 lin3zh4_num.root6). Qed.
Lemma turn6 : q=867. Proof. rewrite K6. exact (proj1 lin3zh4_num.turn6). Qed.
Lemma empty6 : lin3e670_initial.rootEmpty k C. Proof. rewrite K6,(proj1 lin3zh4_num.root6). exact (proj2 lin3zh4_num.root6). Qed.
Lemma mark6 : 0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q. Proof. exact (lin3w23_marker.last_marker k ge6 (lin3ya1_gaps.scale64 k ge6)). Qed.
(* The two rows *)
Definition st6 (j:nat) : lin3xz1_state.xstate := lin3xz1_state.Old (lin3ya6_lcover.kindE k j).
Lemma row0 : rU k 0=207 /\ rM k 0=209 /\ lin3ya6_lcover.kindE k 0=lin3xv4_state.Reg lin3xu0_state.Paid /\ lin3xv6_cover.paid k 0.
Proof.
 rewrite K6. pose proof lin3zh5_dates.date0 as (A & T). pose proof lin3zh5_dates.final6 as M.
 assert (Pd:lin3xv6_cover.paid 6 0) by (split;[rewrite A,M;lia|exact T]).
 exact (conj A (conj M (conj (lin3ya6_lcover.paid_reg 6 0 ltac:(lia) ltac:(lia) Pd) Pd))).
Qed.
Lemma row1 : rU k 1=49 /\ rM k 1=49 /\ lin3ya6_lcover.kindE k 1=lin3xv4_state.Reg lin3xu0_state.Tie.
Proof.
 rewrite K6. pose proof lin3zh5_dates.date1 as (A & M). exact (conj A (conj M (lin3ya6_lcover.tie_reg 6 1 (eq_trans A (eq_sym M))))).
Qed.
Lemma good6 j : j<=1 -> lin3ze1_cover.GoodT k j (st6 j).
Proof.
 intro J. pose proof row0 as (A0 & M0 & _ & P0). pose proof row1 as (A1 & M1 & _). apply lin3zf0_level.settled;[exact ge6|rewrite K6;lia|rewrite root6;lia| | |].
 - intros i ->. destruct i as [|i];[rewrite A0;lia|lia].
 - destruct j as [|[|j]];[rewrite A0;lia|rewrite A1;lia|lia].
 - destruct j as [|[|j]];[right;exact P0|left;rewrite A1,M1;reflexivity|lia].
Qed.
Definition rows6 (X:list run) : list run := lin3f27_fold.rowsRuns [lin3xu0_state.rowV k 0 false lin3xu0_state.Paid] (lin3f27_fold.rowsRuns [lin3xu0_state.rowV k 1 false lin3xu0_state.Tie] X).
Lemma rows_are X : lin3xz1_state.xrowsB k 0 false (lin3xz1_grow.rowsX k st6 0 2) X=rows6 X.
Proof.
 unfold lin3xz1_grow.rowsX,st6. cbn [List.seq List.map lin3xz1_state.xrowsB lin3xz1_state.xrowB lin3xz1_state.xCarry]. rewrite (proj1 (proj2 (proj2 row0))),(proj2 (proj2 row1)). reflexivity.
Qed.
Lemma mark_le d r u : lin3e659_bound.wideMarker d r u<=u/2. Proof. exact (proj1 (lin3e653_find.boundary_spec _ _)). Qed.
Lemma grow_le d r u m : u<=m -> lin3f27_link.rowGrow d r u m<=(m-u)*(dP d+3)+m+u+3*dP d+10.
Proof.
 intro H. unfold lin3f27_link.rowGrow. pose proof (Nat.Div0.mul_div_le u 2) as A.
 assert (B:lin3e716_iter.savedCount d r u (u/2) (m-u)<=m).
 { destruct (m-u) as [|a] eqn:E;cbn [lin3e716_iter.savedCount];[lia|]. pose proof (mark_le d r (u+a)). pose proof (Nat.Div0.mul_div_le (u+a) 2). lia. }
 lia.
Qed.
Theorem walk6 f : exists gr b fl,fl<>lin3f27_link.FV /\ gr<=80*P+800 /\
 forall lo hi,Z.to_nat (12-536870912)+(dP (profile k 0)+39)<=lo -> hi+gr+4<=lin3e714_train.limit (Pnx P) -> lin3xv4_link.walkB 10%Z (Pnx P) (f,3) (fl,b) lo hi gr 2 rows6.
Proof.
 pose proof (lin3ze1_cover.rowsW_walk k st6 ge6 2 0 false f ltac:(rewrite K6;lia) (fun i I=>good6 i ltac:(lia))) as W.
 specialize (W ltac:(intros i _ I E;exfalso;assert (i=0) by lia;subst i;unfold st6 in E;rewrite (proj1 (proj2 (proj2 row0))) in E;discriminate E)).
 specialize (W (fun _=>lin3ze1_cover.rx_plain k 0 (st6 0) f ge6 ltac:(rewrite K6;lia) (good6 0 ltac:(lia)))).
 eexists. exists 3. eexists. split;[|split;[|intros lo hi Lo Hi;pose proof (W lo hi Lo ltac:(exact Hi)) as W1;intros u s U0 F;destruct (W1 u s U0 F) as (o & l & e & u' & A & B & D & E & G);exists o,l,e,u';refine (conj A (conj B (conj D (conj E _))));intro X;rewrite <-rows_are;exact (G X)]].
 - unfold lin3xz1_grow.rowsX,st6. cbn [List.seq List.map lin3ze1_cover.tlast]. rewrite (proj1 (proj2 (proj2 row0))),(proj2 (proj2 row1)),(proj1 row1). cbn [lin3ze1_cover.tnext].
   unfold lin3ze1_read.tieNx. change (lin3w12_level.slotOf (Z.of_nat 49)) with 0. destruct (lin3w12_level.isF1 _);discriminate.
 - unfold lin3xz1_grow.rowsX,st6. cbn [List.seq List.map lin3xz1_state.xrowsG lin3xz1_state.xrowG]. rewrite (proj1 (proj2 (proj2 row0))),(proj2 (proj2 row1)). cbn [lin3xv4_state.erowG lin3f27_fold.rowsGrow lin3xu0_state.rowV lin3xu0_state.lim].
   rewrite (proj1 row0),(proj1 (proj2 row0)),(proj1 row1). match goal with |- context[lin3xu0_state.lim k 1 ?b0] => change (lin3xu0_state.lim k 1 b0) with (lin3e565_tail.thirdLength (rU k 0)) end. rewrite ?(proj1 row0). change (lin3e565_tail.thirdLength 207) with 49.
   pose proof (grow_le (rD k 0) (rR k 0) 207 209 ltac:(lia)) as G0. pose proof (grow_le (rD k 1) (rR k 1) 49 49 (le_n _)) as G1.
   change (dP (rD k 0)) with (Pnx P) in G0. change (dP (rD k 1)) with (Pnx (Pnx P)) in G1. unfold Pnx in G0,G1. lia.
Qed.
(* The stop: MergeTwo, full, its reading taken with nineteen words spare *)
Lemma turns6 : lin3v08_fold.uT n=434.
Proof.
 assert (Hn:n=2) by (pose proof K6 as H;clear - H;unfold level in H;lia).
 unfold lin3v08_fold.uT. rewrite turn6,Hn. destruct (lin3v05_front.cnt_closed 3) as [C1 C2]. change (4^(3+2)) with 1024 in C1,C2.
 assert (E:lin3e137_cnt.cntA 3 false=2*3923) by lia. unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount. rewrite E. reflexivity.
Qed.
Lemma lp3 : lin3e56_memo.lp (lin3e72_ind.seqL 3)=15*1000+698.
Proof. pose proof lin3e742_level.eighth_top as E. pose proof (lin3e84_seq.lp_S 3) as F. lia. Qed.
Lemma scale6 : exists p0,P0K k=p0 /\ 3*p0+11=23*4096 /\ PK k=2*p0+2 /\ P=8*p0+16 /\ dP (profile k 0)=512*p0+1192 /\ lin3e456_mar.sweep_size (S n)=(94*1000+207).
Proof.
 exists (P0K k). split;[reflexivity|]. split;[rewrite K6;exact lin3zh8_top.pow6|]. split;[reflexivity|]. split;[unfold upperP,Pnx,PK;lia|].
 split;[rewrite lin3e684_depth.price_at;exact (lin3zh8_top.pl4 k)|].
 assert (Hn:n=2) by (pose proof K6 as H;clear - H;unfold level in H;lia). rewrite Hn. unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC. pose proof lp3 as L. lia.
Qed.
Definition qe6 := lin3v14_twin.qeMP n.
Lemma qe_size : exists x p0,PK k=2*p0+2 /\ 3*p0+11=23*4096 /\ P=8*p0+16 /\ dP (profile k 0)=512*p0+1192 /\ qe6=x /\ 434*(2*p0+5)+3*(2*p0+2)+(94*1000+207)+9+1739<=x<=434*(2*p0+5)+3*(2*p0+2)+(94*1000+207)+9+1745.
Proof.
 destruct scale6 as (p0 & _ & S1 & S2 & S3 & S4 & S5). exists qe6,p0. split;[exact S2|]. split;[exact S1|]. split;[exact S3|]. split;[exact S4|]. split;[reflexivity|].
 unfold qe6,lin3v14_twin.qeMP. cbv zeta. rewrite turns6,turn6,S5,S2. change (Nat.even 434) with true. cbv iota. lia.
Qed.
Lemma big_limit x : 1000<=x -> 16*(1000*x)<=lin3e714_train.limit x.
Proof. intro H. pose proof (lin3v05_end.limit_lin x 1000 H). lia. Qed.
Theorem stop6 rear (c:Q*tape) : lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\
 lin3i03_meter.metAt (lin3i08_pass.startMeter (S n) (lin3e91_chain.Fb1R (S n))) (S n) (lin3h97_link.frontS 9 P lin3f27_link.F1 (qe6+lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) dst.
Proof.
 intro Site. pose proof (proj2 lin3zh4_num.turn6) as F. rewrite <-K6 in F. destruct F as (F & _).
 destruct qe_size as (x & p0 & S1 & S2 & S3 & S4 & Ex & X).
 pose proof (mark_le (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) as Mk. pose proof turn6 as Q6. pose proof (big_limit P ltac:(clear - S2 S3;lia)) as BL.
 assert (Eq2:q/2=433) by (rewrite Q6;reflexivity). rewrite Eq2 in Mk.
 destruct (lin3xs4_stop.occ_pinch_two_reading n rear c ltac:(rewrite K6;reflexivity) ge6 F ltac:(rewrite turns6;clear;lia) Site
   ltac:(change (lin3v14_twin.qeMP n) with qe6;rewrite Ex;clear - S2 S3 X Mk BL;lia) (fun _=>mark6)) as (dst & Run & At).
 exists dst. split;[exact Run|]. unfold lin3v14_twin.frMP in At. rewrite turns6 in At. exact At.
Qed.
Lemma cap6 : (lin3i08_pass.startMeter (S n) (lin3e91_chain.Fb1R (S n))<=p4 (lin3e584_plan.altitude 7 1-7))%Z.
Proof.
 assert (Hn:n=2) by (pose proof K6 as H;clear - H;unfold level in H;lia). rewrite Hn.
 refine (Z.le_trans _ _ _ (lin3i18_meter.start_cap 3 _ eq_refl) _). rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof lp3 as L. destruct lin3zh8_top.sizes6 as (p0 & T & S1 & _ & _ & S4 & _ & S6 & _ & S8 & _). rewrite L. clear - S1 S6 S8. lia.
Qed.
(* The empty root *)
Theorem root_walk6 : exists f,lin3xt2_prod.WalkG n0 (S q) (lin3xt2_prod.ofOld n0 (lin3xs4_roots.voidR n0 f)) /\ lin3xs4_roots.RootLawB n0 (lin3xs4_roots.voidR n0 f).
Proof.
 pose proof empty6 as E. pose proof root6 as C6. pose proof turn6 as Q6. assert (Big:2*(8*k+64)<=C) by (rewrite C6,K6;lia).
 destruct (lin3v15_empty.empty_slots k ge6 E ltac:(rewrite C6;lia)) as (_ & Fr0). assert (Fr:exists f,lin3i42_link.botG (lin3f27_link.FE,3) (lin3v15_empty.emptySlot k)=(f,3)) by (destruct Fr0 as [(_ & F)|(_ & F)];eexists;exact F).
 destruct Fr as (f & Fr). exists f.
 destruct (lin3v15_empty.empty_layers k ge6 mark6 E) as (Cq & _).
 assert (Hh:S (lin3e259_index.markerAt 2 C)<=S C/2+1) by (rewrite C6;vm_compute;lia).
 assert (Gd:forall fr lo hi,fr<>lin3f27_link.FV -> Pnx P+39<=lo -> hi+lin3f27_link.rowGrow (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S C) (S q)+3<=lin3e714_train.limit P ->
   lin3v13_link.rowGuardV 9%Z (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S C) (S (lin3e259_index.markerAt 2 C)) (S q) (lin3v15_empty.emptySlot k) (fr,3) lo hi).
 { intros fr lo hi Nf Lo Hi. exact (proj1 (proj2 (proj2 (lin3v15_empty.empty_guard k fr lo hi ge6 E Big mark6 Nf Lo Hi)))). }
 destruct qe_size as (x & p0 & S1 & S2 & S3 & S4 & _ & _). split.
 - apply (lin3xt2_prod.old_root n0 (S q));[clear;lia| |].
   + split;[split;[cbn;clear;lia|intro X;exfalso;exact (X eq_refl)]|]. split;[exact Cq|]. split;[exact Hh|]. split;[exact Fr|]. split;[exact Logic.I|exact Gd].
   + destruct (Gd lin3f27_link.FE (Pnx P+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
     pose proof (grow_le (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S C) (S q) ltac:(rewrite C6,Q6;clear;lia)) as G. change (dP (lin3e257_measured.lowD k 3)) with P in G. rewrite C6,Q6 in G|-*.
     pose proof (big_limit P ltac:(clear - S2 S3;lia)) as BL. clear - G BL S2 S3. lia.
 - intros B c At. destruct (lin3v15_empty.empty_not_first k C ge6 E) as [NF NU].
   destruct (lin3xi2_site.root_siteB n B c ge6 (or_intror (or_intror E)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
   pose proof (lin3xs4_stop.site_zero n B dst S0) as S5. unfold lin3xi2_rear.lastRearB,lin3xi2_seed.seedB in S5. cbv zeta in S5.
   destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|].
   unfold lin3xs4_roots.voidR,lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3v15_empty.emptySlot. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv]. cbv zeta.
   destruct (lin3e720_land.slots k C) as [[[a G] y] b]. exact S5.
Qed.
(* The pass, the root and the two rows joined: lin3xv4_prod.product_levelL at level 6 *)
Theorem product6 (X:list run) (c:Q*tape) : c0 -[tm]->+ c -> lin3xi2_seed.atRootB n (rows6 X) c ->
 exists M b fl q' e,c -[tm]->+ e /\ fl<>lin3f27_link.FV /\ 2*dP (profile k 0)+1<=q'<=16*dP (profile k 0) /\ (M<=p4 (lin3e584_plan.altitude 7 1-7))%Z /\
  lin3i44_tape.atGM M (S n) 12 (dP (profile k 0)) (fl,b) q' X e.
Proof.
 intros Start At0. destruct root_walk6 as (f & (U0 & Uq & dh & D1 & D2 & Wk0) & Law). destruct (Law _ c At0) as (c1 & Run0 & Site).
 destruct (stop6 _ c1 Site) as (mid & Run1 & At). set (M:=lin3i08_pass.startMeter (S n) (lin3e91_chain.Fb1R (S n))) in *.
 destruct (walk6 f) as (gr & b & fl & Nfl & Gr & Lk).
 pose proof root6 as C6. pose proof turn6 as Q6. destruct qe_size as (x & p0 & S1 & S2 & S3 & S4 & Ex & Sx).
 unfold lin3xt2_prod.ofOld,lin3xs4_roots.voidR in *. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv lin3xs4_product.rF] in *.
 unfold lin3xs4_product.rearOf in At. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in At.
 unfold lin3xt2_prod.walkB in Wk0. cbn [lin3xt2_prod.gU] in Wk0.
 assert (Dh:dh<=25) by (clear - D2 C6 Q6;lia). pose proof (Nat.mul_le_mono_r _ _ (P+3) Dh) as Dm. set (dP3:=dh*(P+3)) in *. clearbody dP3.
 replace (S q-S C) with (S (q-S C)) in Wk0 by (rewrite C6,Q6;reflexivity).
 match type of Wk0 with forall fr y s,_ -> _ -> _ -> lin3h97_link.frontS 9 P fr (y+?sc) s -> _ => assert (Es:sc=lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) by
  (unfold lin3e716_iter.savedCount;replace (S C+(q-S C)) with q by (rewrite C6,Q6;reflexivity);reflexivity);rewrite <-Es in At end.
 pose proof (big_limit P ltac:(clear - S2 S3;lia)) as BL. pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 rewrite Ex in At.
 assert (E23:S (q-S C)=23) by (rewrite C6,Q6;reflexivity).
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,q2<=x+(dP3+S C+3*P+12)+gr /\ x+23*(P+3)<=q2+5 /\ lin3i42_link.stateG 12 (dP (profile k 0)) (fl,b) q2 e).
 match type of At with lin3i03_meter.metAt _ _ ?F (den ?B0) _ =>
  assert (St:forall s,F s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\ den B0 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Wk0 lin3f27_link.F1 x s ltac:(discriminate) ltac:(unfold Pnx;clear - S2 S3 Sx;lia) ltac:(clear - S2 S3 Sx BL Dm C6;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & B1 & B1' & B2 & Dn1).
   destruct (Lk (x-5) (x+(dP3+S C+3*P+12)) ltac:(rewrite S4;clear - S2 Sx;lia) ltac:(clear - S2 S3 Sx BL LM Gr Dm C6;lia) q1 e1 ltac:(clear - B1 B1' Sx;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & Y1 & Y2 & Dn2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[clear - Y2 B1';lia|]. split;[rewrite E23 in B2;clear - B2 Y1;lia|exact M2].
   - cbv beta. rewrite Dn1,Dn2. reflexivity. }
 destruct (lin3i03_meter.met_step M (S n) _ Qe _ (den X) mid St At) as (e & Run2 & (e0 & We & G0 & t & (q' & Hi & Lo & Fe) & Rp & Ec & Mt)).
 exists M,b,fl,q',e. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run1) Run2)|]. split;[exact Nfl|].
 split;[clear - S2 S3 S4 C6 Sx Gr Hi Lo Dm;lia|]. split;[exact cap6|]. exists e0,We,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
(* Row three (tie) and row two (paid) to the root *)
Theorem arrive6 X c : lin3e767_four.thirdStart n X c -> exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (rows6 X) dst.
Proof.
 intro St. pose proof row0 as (_ & _ & _ & (N0 & Pd)). pose proof row1 as (A1 & M1 & _).
 destruct (lin3xu8_three.third_any n X c lin3xu0_state.Tie ge6 ltac:(discriminate) (eq_trans A1 (eq_sym M1)) St) as (d1 & Run1 & At1).
 assert (Tl:lin3e786_switch.secondToll k=true) by (unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;exact Pd).
 assert (Ok:lin3e786_test.secondOK k=true) by (unfold lin3e786_test.secondOK;cbv zeta;rewrite Tl;reflexivity).
 destruct (lin3e786_fields.to_root n _ d1 ge6 (proj1 (lin3e786_test.second_decides k ge6) Ok) At1) as (root & Run2 & At2).
 exists root. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. pose proof (lin3ya6_parts.root_bare n0 _ root At2) as At3.
 rewrite (lin3i08_ten.second_row k C _ Tl (lin3v18_second.horizon_final k ge6)) in At3. exact At3.
Qed.
End Six.
(* Level 7 is entered from the blank tape by the step at level 6 *)
Theorem level6 : exists src:Q*tape,c0 -[tm]->+ src /\ lin3v05_end.entW 2 0 src.
Proof.
 destruct lin3zh3_start.six_paid as (c & Run & Pd). assert (Hk:level 2=6) by reflexivity.
 assert (H10:lin3e565_tail.thirdLength (lin3e653_start.horizonY (level 2))=10) by exact (eq_ind_r (fun k=>lin3e565_tail.thirdLength (lin3e653_start.horizonY k)=10) lin3zh5_dates.ten6 Hk).
 destruct (lin3zh6_ten.ten6 2 false lin3zh1_entry.q6 1 c (le_n _) H10 Pd) as (w & R & digit & c2 & Run2 & Hold & St & _ & _ & Sf).
 pose proof (lin3zh8_top.top6 2 w R digit Hk Hold Sf) as Top.
 destruct (arrive6 1 Hk _ c2 St) as (c3 & Run3 & At3).
 pose proof (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) Run3) as Start.
 destruct (product6 1 Hk _ c3 Start At3) as (M & b & fl & q' & e & Run4 & Nfl & Qb & Cap & At4).
 destruct (Top M q' b fl e Nfl Qb Cap (progress_trans _ _ _ _ Start Run4) At4) as (dst & Go & En).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ Start Run4) Go) En).
Qed.
End lin3zh9_level.

Module lin3zf0_entry.
(* Level 7 is entered from the blank tape by the step at level 6 (lin3zh9_level); then level 8's entry by the general step *)
Theorem entry7 : exists src:Q*tape,c0 -[lin3r_rules.tm]->+ src /\ lin3v05_end.entW 2 0 src.
Proof. exact lin3zh9_level.level6. Qed.
Theorem eight_by_general_step : exists dst:Q*tape,c0 -[lin3r_rules.tm]->+ dst /\ lin3i22_rear.nextAt 3 1 false (lin3v05_end.Wk 4 1) dst.
Proof.
 destruct entry7 as (src & R & W). destruct (lin3zf0_level.level7 src R W) as (dst & R2 & N). exists dst. split;[exact (progress_trans _ _ _ _ R R2)|exact N].
Qed.
End lin3zf0_entry.

Module lin3z01_entry8_run.
Import List lin3r_rules.
Theorem blank_eight_entry : exists dst:Q*tape,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 3 1 false (lin3v05_end.Wk 4 1) dst.
Proof. exact lin3zf0_entry.eight_by_general_step. Qed.
End lin3z01_entry8_run.
