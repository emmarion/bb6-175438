From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e720_land lin3e729_inner lin3e729_slots lin3e756_wide lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e787_site lin3e93_sweep lin3ex4_pass lin3ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3h97_link lin3i03_meter lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i47_put lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_c_w29_pinch lin3x47_face lin3x47_link lin3xb7_link lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xs4_stop lin3xs4_product lin3xs4_parts lin3e786_test.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
From L3 Require lin3ya0_width lin3ya0_z_w48_fast lin3xv4_visit lin3xv4_link lin3xv4_state lin3xt2_prod lin3xu0_level lin3xu0_state lin3xb7_link.
From L3 Require Import lin3xt2_prod.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
(* lin3xv4_prod (stage lin3xv4): THE REGULAR PRODUCT (pinch and fold) WITH THE ROWS A MAP OF RUNS.
   lin3xt2_prod freed the bottom of the root; the rows above it were still a list of rowD, and a leaned row (train of another size) is not a rowD.
   RowsL f B   : from front f the rows, whose runs are B X over any X, are walkable (lin3xv4_link.walkB) and end with front F1; growth gr as in RowsOK
   EntryL R B  : the entry reaches the stop's site with rear rearG R (B X)
   product_levelL : any stop, any root part (WalkG), any such rows.   old_rows : every RowsOK list is an instance.
   estate_rows : RowsL for ANY list of row states Reg / Lean (lin3xv4_state.erows_sound), size by raise_grow. *)
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation RowsOK := lin3xs4_product.RowsOK.
Local Notation topOK := lin3xs4_product.topOK.
Local Notation walkM := lin3xv4_link.walkB.
Section Product.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Definition RowsL (f:lin3f27_link.front) (B:list run->list run) : Prop := exists gr b,16*gr<=16*rowsGrow (lin3i48_shape.rowsOf k z)+T /\
 forall lo hi,T+39<=lo -> hi+2*gr+4<=limit (Pnx P) -> walkM 10%Z (Pnx P) (f,3) (F1,b) lo hi gr (3+z) B.
Definition EntryL (R:rootG) (B:list run->list run) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ siteR n (rearG n0 R (B X)) c.
Theorem product_levelL mm R B :
 k=z+7 -> StopOK n z mm -> WalkG n0 mm R -> EntryL R B -> RowsL (gF R) B ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz (M & fr & qe & h & Lv & Sz) (U0 & Uq & dh & D1 & D2 & Wk0) En (gr & b & Gz & Lk) src Start Nx.
 destruct (En src Start Nx) as (c & X & Run0 & Top & Site).
 destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof (lin3i08_join.root_scale k) as Ed.
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 assert (At:exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 P fr (qe+savedCount d r (gU R) (gH R) (mm-gU R)))
   (den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R (B X)))) mid).
 { destruct Lv as [(-> & LP)|(-> & _ & LP)];destruct (LP _ c Site) as (mid & Run & At);exists mid;(split;[exact Run|]);unfold rearG in At.
   - replace (S q-gU R) with (S (q-gU R)) by lia.
     replace (savedCount d r (gU R) (gH R) (S (q-gU R))) with (wideMarker d r q) by (unfold savedCount;replace (gU R+(q-gU R)) with q by lia;reflexivity). exact At.
   - match type of At with context[lin3e716_rear.putRear _ _ _ _ (rearAfter _ _ ?a ?m _ ?B0)] => destruct (lin3i47_put.put_rear d r a m q B0 ltac:(lia)) as (Ew & Es) end.
     rewrite Es,<-Ew. exact At. }
 destruct At as (mid & Run1 & At).
 set (g:=lin3xt2_prod.walkB n0 dh R) in *.
 pose proof (fun q' lo hi=>lin3xs4_product.band n z qe (gU R) mm dh (turnsLeft (S n) h) (gr) q' Kz U0 ltac:(lia) Mm D1 D2 Gz V1 V2 Q1 Q2 lo hi) as Bd. cbv zeta in Bd.
 change (dh*(dP d+3)+gU R+3*dP d+12) with g in Bd.
 destruct (Bd (qe+g+gr)) as (_ & Bh);[unfold g,lin3xt2_prod.walkB;change (dP d) with P;pose proof (Nat.mul_le_mono_r _ _ (P+3) D1);lia|apply le_n|].
 destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 assert (PT:P<=T) by (clear - Rf;unfold Pnx in *;lia).
 set (sc:=savedCount d r (gU R) (gH R) (mm-gU R)) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,q2<=qe+g+gr /\ qe+(mm-gU R)*(P+3)<=q2+2*(3+z)+1 /\
   lin3i42_link.stateG (10+Z.of_nat ((3+z))) (lin3f27_fold.liftP ((3+z)) (Pnx P)) (F1,b) q2 e).
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B0) _ =>
  assert (St:forall s,lin3h97_link.frontS 9 P fr (qe+sc) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\ den B0 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Wk0 fr qe s Nf ltac:(clear - S1 Rf;lia) ltac:(fold g;clear - Bh Lu Rf;unfold Pnx in Rf;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & B1 & B1' & B2 & Dn1). fold g in B1'.
   destruct (Lk (qe-(2*(3+z)+1)) (qe+g) ltac:(clear - S1;lia) ltac:(clear - Bh Lu LM S1;lia) q1 e1 ltac:(clear - B1 B1' S1;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & Y1 & Y2 & Dn2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[clear - Y2 B1';lia|]. split;[clear - B2 Y1;lia|exact M2].
   - cbv beta. rewrite Dn1,Dn2. reflexivity. }
 destruct (lin3i03_meter.met_step M (S n) _ Qe _ (den X) mid St At) as (e & Run2 & (e0 & We & G0 & t & (q' & Hi & Lo & Fe) & Rp & Ec & Mt)).
 assert (End:lin3i44_tape.atGM M (S n) (10+Z.of_nat ((3+z))) (lin3f27_fold.liftP ((3+z)) (Pnx P)) (F1,b) q' X e).
 { exists e0,We,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))). }
 rewrite lin3i48_shape.scale_top in End. replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
 pose proof (Bd q' Lo Hi) as Qb.
 pose proof (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run1) Run2) as Run.
 destruct (Top M q' b e Qb Cap (progress_trans _ _ _ _ Start Run) End) as (dst & Go & N).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Go)|exact N].
Qed.
(* the old rows are rows here *)
Theorem old_rows f ws : RowsOK n0 z f ws -> RowsL f (rowsRuns ws).
Proof.
 intros (Len & Gz & b & Lk). exists (rowsGrow ws),b. split;[exact Gz|]. intros lo hi Lo Hi q0 s Q0 H.
 destruct (Lk lo hi Lo Hi q0 s ltac:(rewrite Len;exact Q0) H) as (o & l & e & q' & R & M & A1 & A2 & _ & D). rewrite Len in M,A1.
 exists o,l,e,q'. split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|exact D].
Qed.
Theorem old_entry R ws : EntryG n0 z R ws -> EntryL R (rowsRuns ws).
Proof. intro E. exact E. Qed.
(* the root's layers are walkable at the stop's size (inside lin3xs4_product.product_level, here a lemma): every installed root part walks *)
Theorem old_walk mm R : k=z+7 -> StopOK n z mm -> lin3xs4_product.RootOK n0 mm R -> WalkG n0 mm (ofOld n0 R).
Proof.
 intros Kz (M & fr & qe & h & Lv & Sz) Ro. pose proof Ro as ((U0 & Up) & Uq & Hh & Fr & Pay & Gd). destruct Sz as (Nf & Hh' & (W1 & W2) & _).
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 apply old_root;[exact Mm|exact Ro|].
 destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 destruct (Gd FE (Pnx P+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
 assert (Gn:rowGrow d r (lin3xs4_product.rU R) mm<=rowGrow d r C mm+1).
 { destruct (Nat.eq_dec (lin3xs4_product.rU R) C) as [E|E];[rewrite E;lia|]. replace (lin3xs4_product.rU R) with (S C) by lia. replace mm with (S (mm-1)) by lia. apply lin3w48_c_w29_pinch.grow_next. lia. }
 clear - S1 S4 Lu Gn. lia.
Qed.
(* any list of row states *)
Fixpoint ecosts (j:nat) (b:bool) (us:list (Z*lin3xv4_state.estate)) : nat := match us with nil => 0 | (_,st)::us' => lin3xu0_level.cost k j b+ecosts (S j) (lin3xv4_state.eCarry st) us' end.
Lemma egrow us : 7<=k -> forall j b,lin3xv4_state.eFacts k j us -> lin3xv4_state.erowsG k j b us<=rowsGrow (List.map (lin3xu0_level.oldV k) (List.seq j (length us)))+ecosts j b us.
Proof.
 intro K. induction us as [|[U st] us IH];intros j b F;[apply Nat.le_0_l|]. cbn [lin3xv4_state.eFacts] in F. destruct F as (F0 & _ & _ & F).
 cbn [lin3xv4_state.erowsG length List.seq List.map ecosts]. pose proof (IH (S j) (lin3xv4_state.eCarry st) F) as B.
 change (lin3xu0_level.oldV k j::List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))) with ([lin3xu0_level.oldV k j]++List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))).
 rewrite lin3xe2_rows.grow_app.
 assert (A:lin3xv4_state.erowG k j b st<=rowsGrow [lin3xu0_level.oldV k j]+lin3xu0_level.cost k j b).
 { destruct st as [s|];[exact (lin3xu0_level.rowV_grow k j b s K F0)|]. cbn [lin3xv4_state.erowG]. unfold lin3xu0_level.oldV,lin3xu0_state.lim,lin3xu0_level.cost. cbv zeta. rewrite lin3xu0_level.grow_one.
   destruct (lin3xu0_row.date_stop k j K) as (Le & _). destruct b;[exact (lin3xu0_level.raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n]. }
 lia.
Qed.
Definition elow (us:list (Z*lin3xv4_state.estate)) : bool := List.forallb (fun p=>negb (lin3xv4_state.eCarry (snd p))) (List.skipn 2 us).
Lemma ecosts_none us : forall j,List.forallb (fun p=>negb (lin3xv4_state.eCarry (snd p))) us=true -> ecosts j false us=0.
Proof.
 induction us as [|[U st] us IH];intros j Q;[reflexivity|]. cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [ecosts lin3xu0_level.cost].
 destruct (lin3xv4_state.eCarry st);[discriminate Q0|]. exact (IH _ Q).
Qed.
Lemma ecosts_low b us : elow us=true -> ecosts 0 b us<=lin3xu0_level.cost k 0 true+lin3xu0_level.cost k 1 true+lin3xu0_level.cost k 2 true.
Proof.
 assert (Cb:forall j c,lin3xu0_level.cost k j c<=lin3xu0_level.cost k j true) by (intros j c;destruct c;[apply le_n|apply Nat.le_0_l]).
 destruct us as [|[U2 s2] [|[U3 s3] us]];intro H.
 - apply Nat.le_0_l.
 - cbn [ecosts]. pose proof (Cb 0 b). lia.
 - unfold elow in H. cbn [List.skipn] in H. cbn [ecosts]. pose proof (Cb 0 b). pose proof (Cb 1 (lin3xv4_state.eCarry s2)).
   destruct us as [|[U4 s4] us];[cbn [ecosts];lia|]. cbn [List.forallb snd] in H. apply andb_prop in H. destruct H as (H4 & H).
   cbn [ecosts]. destruct (lin3xv4_state.eCarry s4);[discriminate H4|]. rewrite (ecosts_none us _ H). pose proof (Cb 2 (lin3xv4_state.eCarry s3)). lia.
Qed.
Theorem estate_rows {wdt:lin3ya0_width.Width} (X M:Z) tb tw b us f : k=z+7 -> 2<=z -> (Z.of_nat k<=1000000)%Z -> lin3e83_law.pK k=X -> (forall j,tb j=lin3w48_fast.direct k X j) -> (forall j,tw j=lin3ya0_z_w48_fast.direct k X j) -> Z.of_nat (lin3xu0_row.rM k 0)=M ->
 (b=true -> lin3xu0_state.raisedOK k 0) -> (b=true -> f<>FV) -> length us=3+z -> elow us=true -> lin3xv4_state.erowsS k X tb tw 0 b M us=true -> lin3xv4_state.elast f us=F1 ->
 RowsL f (lin3xv4_state.erowsB k 0 b us).
Proof.
 intros Kz Z2 Kb EX Tb Tw EM Rs Nf Ln Lc S0 La. assert (K:7<=k) by lia.
 destruct (lin3xv4_state.erows_sound k X tb tw K Kb EX Tb Tw us 0 b M f ltac:(lia) EM Rs Nf S0) as (Fs & W). rewrite Ln,La in W.
 exists (lin3xv4_state.erowsG k 0 b us),3. split.
 - rewrite (lin3xu0_level.old_rows k z K),<-Ln. pose proof (egrow us K 0 b Fs) as G. pose proof (ecosts_low b us Lc) as Co. pose proof (lin3xu0_level.sum_small n0 z Kz Z2) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (lin3xu0_row.rD k 0)) with (Pnx P) in W.
   apply W;[change (lin3f27_fold.liftP (3+z) (Pnx P)+39<=lo);rewrite (lin3i48_shape.scale_top k z);exact Lo|lia].
Qed.
End Product.
