(* lin3ya8_z_xv4_prod: lin3xv4_prod over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya6/gen8c.py (generator of lin3ya8): only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e259_index lin3e504_hist lin3e584_row lin3e671_law lin3e714_train lin3e716_iter lin3e716_rear lin3e756_wide lin3e786_fields lin3e786_switch lin3e93_sweep lin3f27_fold lin3f27_link lin3xs6_z_h97_link lin3i03_meter lin3i08_join lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3xs6_z_i44_tape lin3i47_put lin3i48_shape lin3i49_form lin3v05_end lin3xs6_z_v15_faceg lin3v18_second lin3w03_size lin3xs6_z_w11_size lin3xs6_z_xb7_link lin3xs4_stop lin3ya3_z_xs4_stop lin3xs4_product lin3ya3_z_xs4_product.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
From L3 Require lin3ya8_z_xv4_link lin3ya8_z_xt2_prod lin3xs6_z_xb7_link.
From L3 Require Import lin3xt2_prod lin3ya8_z_xt2_prod.
From L3 Require Import lin3xv4_prod.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Notation linkOK := lin3xs6_z_xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation topOK := lin3ya3_z_xs4_product.topOK.
Local Notation walkM := lin3ya8_z_xv4_link.walkB.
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
 forall lo hi,Z.to_nat (13+Z.of_nat z-536870912)+(T+39)<=lo -> hi+2*gr+4<=limit (Pnx P) -> walkM 10%Z (Pnx P) (f,3) (F1,b) lo hi gr (3+z) B.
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
 assert (At:exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 P fr (qe+savedCount d r (gU R) (gH R) (mm-gU R)))
   (den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R (B X)))) mid).
 { destruct Lv as [(-> & LP)|(-> & _ & LP)];destruct (LP _ c Site) as (mid & Run & At);exists mid;(split;[exact Run|]);unfold rearG in At.
   - replace (S q-gU R) with (S (q-gU R)) by lia.
     replace (savedCount d r (gU R) (gH R) (S (q-gU R))) with (wideMarker d r q) by (unfold savedCount;replace (gU R+(q-gU R)) with q by lia;reflexivity). exact At.
   - match type of At with context[lin3e716_rear.putRear _ _ _ _ (rearAfter _ _ ?a ?m _ ?B0)] => destruct (lin3i47_put.put_rear d r a m q B0 ltac:(lia)) as (Ew & Es) end.
     rewrite Es,<-Ew. exact At. }
 destruct At as (mid & Run1 & At).
 set (g:=lin3ya8_z_xt2_prod.walkB n0 dh R) in *.
 pose proof (fun q' lo hi=>lin3xs4_product.band n z qe (gU R) mm dh (turnsLeft (S n) h) (gr) q' Kz U0 ltac:(lia) Mm D1 D2 Gz V1 V2 Q1 Q2 lo hi) as Bd. cbv zeta in Bd.
 change (dh*(dP d+3)+gU R+3*dP d+12) with g in Bd.
 destruct (Bd (qe+g+gr)) as (_ & Bh);[unfold g,lin3ya8_z_xt2_prod.walkB;change (dP d) with P;pose proof (Nat.mul_le_mono_r _ _ (P+3) D1);lia|apply le_n|].
 destruct (lin3xs6_z_w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 assert (PT:P<=T) by (clear - Rf;unfold Pnx in *;lia).
 set (sc:=savedCount d r (gU R) (gH R) (mm-gU R)) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,q2<=qe+g+gr /\ qe+(mm-gU R)*(P+3)<=q2+2*(3+z)+1 /\
   lin3xs6_z_i42_link.stateG (10+Z.of_nat ((3+z))) (lin3f27_fold.liftP ((3+z)) (Pnx P)) (F1,b) q2 e).
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B0) _ =>
  assert (St:forall s,lin3xs6_z_h97_link.frontS 9 P fr (qe+sc) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\ den B0 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Wk0 fr qe s Nf ltac:(clear - S1 Rf;lia) ltac:(fold g;clear - Bh Lu Rf;unfold Pnx in Rf;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & B1 & B1' & B2 & Dn1). fold g in B1'.
   destruct (Lk (qe-(2*(3+z)+1)) (qe+g) ltac:(clear - S1;lia) ltac:(clear - Bh Lu LM S1;lia) q1 e1 ltac:(clear - B1 B1' S1;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & Y1 & Y2 & Dn2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[clear - Y2 B1';lia|]. split;[clear - B2 Y1;lia|exact M2].
   - cbv beta. rewrite Dn1,Dn2. reflexivity. }
 destruct (lin3i03_meter.met_step M (S n) _ Qe _ (den X) mid St At) as (e & Run2 & (e0 & We & G0 & t & (q' & Hi & Lo & Fe) & Rp & Ec & Mt)).
 assert (End:lin3xs6_z_i44_tape.atGM M (S n) (10+Z.of_nat ((3+z))) (lin3f27_fold.liftP ((3+z)) (Pnx P)) (F1,b) q' X e).
 { exists e0,We,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))). }
 rewrite lin3i48_shape.scale_top in End. replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
 pose proof (Bd q' Lo Hi) as Qb.
 pose proof (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run1) Run2) as Run.
 destruct (Top M q' b e Qb Cap (progress_trans _ _ _ _ Start Run) End) as (dst & Go & N).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Go)|exact N].
Qed.
Theorem old_rows f ws : RowsOK n0 z f ws -> RowsL f (rowsRuns ws).
Proof.
 intros (Len & Gz & b & Lk). exists (rowsGrow ws),b. split;[exact Gz|]. intros lo hi Lo Hi q0 s Q0 H.
 destruct (Lk lo hi Lo Hi q0 s ltac:(rewrite Len;exact Q0) H) as (o & l & e & q' & R & M & A1 & A2 & _ & D). rewrite Len in M,A1.
 exists o,l,e,q'. split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|exact D].
Qed.
End Product.
