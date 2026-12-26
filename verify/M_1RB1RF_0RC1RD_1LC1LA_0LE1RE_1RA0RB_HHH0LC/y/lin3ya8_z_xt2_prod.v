(* lin3ya8_z_xt2_prod: lin3xt2_prod over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e259_index lin3e504_hist lin3e584_row lin3e671_law lin3e714_train lin3e716_iter lin3e716_rear lin3e756_wide lin3e786_fields lin3e786_switch lin3e93_sweep lin3f27_fold lin3f27_link lin3xs6_z_h97_link lin3i03_meter lin3i08_join lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3xs6_z_i44_tape lin3i47_put lin3i48_shape lin3i49_form lin3v05_end lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v15_faceg lin3v18_second lin3w03_size lin3xs6_z_w11_size lin3x47_link lin3xs6_z_x47_link lin3xs6_z_xb7_link lin3xs4_stop lin3ya3_z_xs4_stop lin3xs4_product lin3ya3_z_xs4_product lin3xs4_parts lin3ya3_z_xs4_parts lin3e786_test.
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
From L3 Require Import lin3xt2_prod.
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
Definition rearG (R:rootG) (B:list run) : list run := rearAfter d r (gU R) (gH R) (S (q-gU R)) (gB R B).
Definition walkB (dh:nat) (R:rootG) : nat := dh*(P+3)+gU R+3*P+12.
Definition WalkG (mm:nat) (R:rootG) : Prop := C<=gU R<=S C /\ gU R<q /\ exists dh,mm-gU R<=dh /\ dh+C<=S (S q) /\
 forall fr y s,fr<>FV -> Pnx P+39<=y -> y+walkB dh R+P+6<=limit P ->
  lin3xs6_z_h97_link.frontS 9 P fr (y+savedCount d r (gU R) (gH R) (mm-gU R)) s ->
  exists o l e y',lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (gF R,3) y' e /\ y<=y'+1 /\ y'<=y+walkB dh R /\ y+(mm-gU R)*(P+3)<=y'+1 /\
   forall X,den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R X)) 0inf=o (den X 0inf).
Definition EntryG (R:rootG) (ws:list lin3f27_fold.rowD) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ siteR n (rearG R (rowsRuns ws X)) c.
Theorem product_levelG mm R ws :
 k=z+7 -> StopOK n z mm -> WalkG mm R -> EntryG R ws -> RowsOK n0 z (gF R) ws ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz (M & fr & qe & h & Lv & Sz) (U0 & Uq & dh & D1 & D2 & Wk0) En (Len & Gz & b & Lk) src Start Nx.
 destruct (En src Start Nx) as (c & X & Run0 & Top & Site).
 destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof (lin3i08_join.root_scale k) as Ed.
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 assert (At:exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 P fr (qe+savedCount d r (gU R) (gH R) (mm-gU R)))
   (den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R (rowsRuns ws X)))) mid).
 { destruct Lv as [(-> & LP)|(-> & _ & LP)];destruct (LP _ c Site) as (mid & Run & At);exists mid;(split;[exact Run|]);unfold rearG in At.
   - replace (S q-gU R) with (S (q-gU R)) by lia.
     replace (savedCount d r (gU R) (gH R) (S (q-gU R))) with (wideMarker d r q) by (unfold savedCount;replace (gU R+(q-gU R)) with q by lia;reflexivity). exact At.
   - match type of At with context[lin3e716_rear.putRear _ _ _ _ (rearAfter _ _ ?a ?m _ ?B)] => destruct (lin3i47_put.put_rear d r a m q B ltac:(lia)) as (Ew & Es) end.
     rewrite Es,<-Ew. exact At. }
 destruct At as (mid & Run1 & At).
 set (g:=walkB dh R) in *.
 pose proof (fun q' lo hi=>lin3xs4_product.band n z qe (gU R) mm dh (turnsLeft (S n) h) (rowsGrow ws) q' Kz U0 ltac:(lia) Mm D1 D2 Gz V1 V2 Q1 Q2 lo hi) as Bd. cbv zeta in Bd.
 change (dh*(dP d+3)+gU R+3*dP d+12) with g in Bd.
 destruct (Bd (qe+g+rowsGrow ws)) as (_ & Bh);[unfold g,walkB;change (dP d) with P;pose proof (Nat.mul_le_mono_r _ _ (P+3) D1);lia|apply le_n|].
 destruct (lin3xs6_z_w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 assert (PT:P<=T) by (clear - Rf;unfold Pnx in *;lia).
 set (sc:=savedCount d r (gU R) (gH R) (mm-gU R)) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,q2<=qe+g+rowsGrow ws /\ qe+(mm-gU R)*(P+3)<=q2+2*length ws+1 /\
   lin3xs6_z_i42_link.stateG (10+Z.of_nat (length ws)) (lin3f27_fold.liftP (length ws) (Pnx P)) (F1,b) q2 e).
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,lin3xs6_z_h97_link.frontS 9 P fr (qe+sc) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\ den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Wk0 fr qe s Nf ltac:(clear - S1 Rf;lia) ltac:(fold g;clear - Bh Lu Rf;unfold Pnx in Rf;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & B1 & B1' & B2 & Dn1). fold g in B1'.
   destruct (Lk (qe-(2*(3+z)+1)) (qe+g) ltac:(clear - S1;lia) ltac:(clear - Bh Lu LM S1;lia) q1 e1 ltac:(rewrite Len;clear - B1 B1' S1;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & Y1 & Y2 & Y3 & Dn2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[clear - Y2 B1';lia|]. split;[clear - B2 Y3;lia|exact M2].
   - cbv beta. rewrite Dn1,Dn2. reflexivity. }
 destruct (lin3i03_meter.met_step M (S n) _ Qe _ (den X) mid St At) as (e & Run2 & (e0 & We & G0 & t & (q' & Hi & Lo & Fe) & Rp & Ec & Mt)).
 assert (End:lin3xs6_z_i44_tape.atGM M (S n) (10+Z.of_nat (length ws)) (lin3f27_fold.liftP (length ws) (Pnx P)) (F1,b) q' X e).
 { exists e0,We,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))). }
 rewrite Len in Lo,End. rewrite lin3i48_shape.scale_top in End. replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
 pose proof (Bd q' Lo Hi) as Qb.
 pose proof (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run1) Run2) as Run.
 destruct (Top M q' b e Qb Cap (progress_trans _ _ _ _ Start Run) End) as (dst & Go & N).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Go)|exact N].
Qed.
Definition ofOld (R:lin3xs4_product.rootD) : rootG := mkG (lin3xs4_product.rU R) (lin3xs4_product.rH R) (lin3xs4_product.baseOf P R) (lin3xs4_product.rF R).
Theorem old_root mm R : S q<=mm<=S (S q) -> lin3ya3_z_xs4_product.RootOK n0 mm R -> lin3v13_scan.guardsV d r (lin3xs4_product.rU R) (lin3xs4_product.rH R) (mm-lin3xs4_product.rU R) -> WalkG mm (ofOld R).
Proof.
 intros Mm ((U0 & Up) & Uq & Hh & Fr & Pay & Gd) Gv. pose proof (lin3i08_join.root_scale k) as Ed.
 split;[exact U0|]. split;[exact Uq|]. unfold ofOld,walkB. cbn [gU gH gB gF].
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gv) as Sv.
 destruct R as [u h pay sv f]. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv lin3xs4_product.rF] in *.
 assert (Um:u<mm) by lia.
 assert (Sv2:savedCount d r u (u/2) (mm-u)<=u/2+1).
 { destruct (mm-u) as [|a] eqn:E;[cbn [lin3e716_iter.savedCount];lia|]. change (savedCount d r u h (S a)<=u/2+1). lia. }
 pose proof (Nat.div_mod_eq u 2) as Dv.
 exists (match pay with None => mm-u | Some _ => S (mm-u) end).
 split;[destruct pay;lia|]. split;[destruct pay as [g|];[specialize (Up ltac:(discriminate));lia|lia]|].
 intros fr y s Nf Lo Hi F.
 assert (GB:rowGrow d r u mm<=(mm-u)*(P+3)+u+3*P+12) by (unfold lin3f27_link.rowGrow;rewrite Ed;clear - Sv2 Dv;lia).
 assert (F':lin3xs6_z_h97_link.frontS 9 (dP d) fr (y+savedCount d r u h (mm-u)) s) by (rewrite Ed;exact F).
 assert (H3:(mm-u)*(P+3)<=(match pay with None => mm-u | Some _ => S (mm-u) end)*(P+3)) by (apply Nat.mul_le_mono_r;destruct pay;lia).
 unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv]. destruct pay as [g|].
 - rewrite <-Ed in Pay.
   specialize (Gd fr y (y+P+3) Nf Lo ltac:(clear - GB Hi;rewrite Nat.mul_succ_l in Hi;lia)).
   destruct (lin3xs6_z_x47_link.row_afterP 9 d r u h mm sv g fr y y y s) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & Dn1);
    [rewrite Ed;exact Gd|exact Pay|exact Um|exact Hh|lia|exact Nf|exact F'|].
   exists o1,l1,e1,q1. rewrite Ed in M1,V1,Dn1. rewrite Fr in M1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|].
   split;[|split;[exact V1|exact Dn1]]. unfold lin3x47_link.growP in W1'. rewrite Ed in W1'. clear - W1' Sv2 Hh Dv. rewrite Nat.mul_succ_l. lia.
 - specialize (Gd fr y y Nf Lo ltac:(clear - GB Hi;lia)).
   destruct (lin3xs6_z_v13_link.row_afterV_lo 9 d r u h mm sv fr y y y s Gd Um Hh ltac:(lia) Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & Dn1).
   exists o1,l1,e1,q1. rewrite Ed in M1,V1,Dn1. rewrite Fr in M1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|]. split;[clear - W1' GB;lia|]. split;[exact V1|exact Dn1].
Qed.
Definition RootLawG (Cr:nat) (R:rootG) : Prop := forall U c,lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG R (secondOut k Cr U)) dst.
Theorem parts_levelG mm R Cr w2 f2 tl : k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 StopOK n z mm -> (lin3xs4_parts.Vis n0 mm -> WalkG mm R) -> RootLawG Cr R -> lin3xs4_parts.SecondLaw n0 Cr w2 -> lin3ya3_z_xs4_parts.SecondOK n0 z (gF R) w2 f2 ->
 lin3xs4_parts.TailLaw n0 z tl -> lin3ya3_z_xs4_parts.RestOK n0 z f2 tl ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz Z1 Zb St Rt Rl (S2 & Sl) So Tl Ro. apply (product_levelG mm R (w2::tl) Kz St).
 - apply Rt. destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
 - intros src Start Nx. destruct (lin3ya3_z_xs4_parts.to_two n0 z Kz Z1 Zb tl Tl src Nx) as (mid & X & R1 & Top & Bt).
   destruct (lin3e786_fields.to_root n _ mid ltac:(clear - Kz;lia) (proj1 (lin3e786_test.second_decides k ltac:(clear - Kz;lia)) S2) Bt) as (root & R2 & At).
   destruct (Rl _ root At) as (c & R3 & Site). rewrite Sl in Site.
   exists c,X. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3)|]. split;[exact Top|exact Site].
 - exact (lin3ya3_z_xs4_parts.rows_compose n0 z _ _ _ _ So Ro).
Qed.
End Product.
