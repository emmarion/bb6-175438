(* lin3xs6_z_xi2_step: lin3xi2_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xi2_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_face lin3xs6_z_xi2_face lin3e774_inside lin3e729_inner lin3xi2_visit lin3xi2_seed lin3xi2_rear lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xs6_z_xi2_spent lin3xi2_num lin3xs6_z_xi2_num lin3xi2_link lin3xs6_z_xi2_link lin3xi2_gone lin3xs6_z_xi2_gone lin3xb7_link lin3xs6_z_xb7_link lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w12_rowg lin3xs6_z_w12_rowg lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w17_rest lin3xs6_z_w48_c_w17_rest lin3ex4_root lin3xs6_z_ex4_root lin3ex4_pass lin3xs6_z_ex4_pass lin3f34_rows lin3i49_final lin3i49_form lin3xs6_z_i49_form lin3v05_step lin3v06_coarse lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e787_site lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v11_rear lin3xs6_z_v11_rear lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_root lin3xs6_z_v15_root lin3v18_second.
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
From L3 Require Import lin3xi2_step.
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
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation zeroTwo := lin3xi2_spent.zeroTwo.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation restT := lin3xs6_z_w48_c_w17_rest.restT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation rowsZ := lin3xi2_face.rowsZ.
Local Notation lastRearB := lin3xi2_rear.lastRearB.
Definition lastPassB n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall B (c:Q*tape),lin3xi2_site.siteB n B c ->
 exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den (lastRearB k B)) mid.
Section Step.
Variables (n0 z:nat) (src:Q*tape) (X U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Hypothesis EX : lin3e83_law.pK k=X.
Hypothesis Fl : fronts U4 us z=F1.
Hypothesis LP : lastPassB n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis E2 : Z.of_nat (horizonX k)=U2.
Hypothesis Sp : zeroTwo k.
Hypothesis Tp : lin3e774_inside.trainPrice (lin3e437_six.secondD k) (lin3e570_row.rowPrice (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k)).
Hypothesis Rs : restT k z X U2 U3 U4 us=true.
Hypothesis Th : lin3xi2_face.threeOK k U2 X=true.
Hypothesis First : lin3e695_law.rootFirst k C.
Hypothesis Cq : C<=q.
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem zero_turn w (R:list run) (c:Q*tape) :
 lin3e729_inner.beforeTwo n (rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R)) c ->
 exists dst q',c -[tm]->+ dst /\ 2*T<=q'<=16*T /\ lin3xs6_z_i44_tape.atGM M (S n) (13+Z.of_nat z) T (F1,3) q' (runsZ T w R) dst.
Proof.
 intro Bt. pose proof K7 as K.
 destruct (lin3xs6_z_xi2_face.third_cut k z X U2 U3 U4 us K Kz EX E2 Rs) as (Yh & Cut).
 pose proof Sp as (M4 & Xm & Bx & Toll & _ & _ & _ & _ & C5). cbv zeta in *.
 set (A:=rowsRuns (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R)).
 assert (Row:rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R)=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (thirdLength (horizonX k)) A).
 { rewrite (lin3i48_shape.retry_row _ _ _ _ A);[reflexivity|]. right. destruct Cut as [E|P];[exfalso;clear - E Yh;lia|exact P]. }
 rewrite Row in Bt. clear Row.
 destruct (lin3xi2_visit.two_arrival n C A c K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 ltac:(clear - Bx;lia)) ltac:(assert (3<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia);clear - C5 H;lia) Tp Toll Yh Bt)
   as ((mid & Run1 & Ar) & Re).
 unfold A in Ar,Re. rewrite (lin3xi2_face.extra_rows k z T w R Sp Cut) in Ar,Re.
 set (B:=rowsRuns (rowsZ k z) (runsZ T w R)) in *.
 destruct (lin3xi2_site.root_siteB n B mid K (or_introl First) (conj Ar (conj Re Logic.I))) as (edge & Run2 & Site).
 destruct (LP B edge Site) as (m2 & Run3 & At).
 rewrite (first_rearB k B First) in At.
 destruct (lin3xs6_z_ex4_root.frontC n0 z Kz Big) as (f & Fr). pose proof Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3xs6_z_ex4_root.sizeG n0 z M fr qe h Kz Sz) as (S1 & S2 & S3).
 pose proof (lin3xs6_z_ex4_root.markQ n0 z Kz P64) as Mq.
 pose proof (lin3xi2_face.grow_rowsZ n z Kz Z1 Xm Yh) as Gz.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (lin3xs6_z_ex4_root.lim_mono n0) as LM.
 pose proof (lin3i08_join.root_scale k) as Ed.
 destruct (lin3xs6_z_v15_root.root_guard_any k fr (qe-(2*(3+z)+1)+2*(3+z)+1) qe K First Big Mq Nf
   ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed;clear - S2 Lu;lia)) as (_ & Rg).
 pose proof (lin3xs6_z_xi2_face.link_rowsZ k z X U2 U3 U4 us f (qe-(2*(3+z)+1)) (qe+rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q)) K Kz EX E2 Sp Rs Th Fl
   ltac:(clear - S1;lia) ltac:(clear - S2 S3 Lu LM Gz;lia)) as Lk.
 rewrite <-Fr in Lk.
 assert (At':lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 (upperP (S (S n)+2)) fr (qe+savedCount (lowD k 3) (lin3e504_hist.due k 0) C (mk2 C) (S q-C)))
   (den (rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (mk2 C) (S q-C) (lin3e729_slots.slotRuns (dP (lowD k 3)) (lin3e720_land.slots k C) B))) m2).
 { replace (S q-C) with (S (q-C)) by (clear - Cq;lia). cbn [lin3e716_iter.savedCount]. replace (C+(q-C)) with q by (clear - Cq;lia). rewrite Ed. exact At. }
 unfold B in At'.
 destruct (lin3xs6_z_xb7_link.met_front_rowsK (F1,3) M (S n) fr qe _ _ C (mk2 C) (S q) _ (rowsZ k z) (qe-(2*(3+z)+1)) qe (runsZ T w R) m2 Ed ltac:(clear - Cq;lia)
   (lin3v10_fold.marker_half C) Nf ltac:(rewrite lin3xi2_face.rowsZ_len;exact Rg) Lk ltac:(rewrite lin3xi2_face.rowsZ_len;clear - S1;lia) At')
   as (dst & q' & Go & W1 & W2 & W3 & End).
 rewrite lin3xi2_face.rowsZ_len in End,W1,W3. change (upperP (S (S n)+2)) with (upperP k) in End.
 rewrite lin3i48_shape.scale_top in End. replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
 exists dst,q'. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3)) Go)|].
 split;[|exact End].
 refine (lin3xi2_face.front_bandZ n z qe C (lin3e720_land.slots k C) _ (rowsGrow (rowsZ k z)) q' Kz ltac:(clear;lia) ltac:(clear - Cq;lia) _ Gz V1 V2 Q1 Q2 _ W2).
 - replace (S q-C) with (S (q-C)) by (clear - Cq;lia). cbn [lin3e716_iter.savedCount]. replace (C+(q-C)) with q by (clear - Cq;lia).
   pose proof Rg as (_ & _ & _ & _ & Gw & _). pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv. pose proof (lin3v10_fold.marker_half C) as Mh.
   replace (S q-C) with (S (q-C)) in Sv by (clear - Cq;lia). cbn [lin3e716_iter.savedCount] in Sv. replace (C+(q-C)) with q in Sv by (clear - Cq;lia). clear - Sv Mh. lia.
 - clear - W3. cbn [lin3i42_low.rowsLowG] in W3|-*. lia.
Qed.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Theorem zero_first : exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 pose proof K7 as K. assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia). pose proof Sz as (_ & _ & _ & _ & _ & Cap).
 destruct (lin3xs6_z_ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Rs) as (X3 & T3 & F4 & Ab).
 pose proof (lin3xs6_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 Rs) as EP.
 destruct Nx as [(b & v & T0 & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]).
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_return_v n b v _ _ z Inner src W EP) as (c & R & U & site & mid & P & _ & _ & _ & _ & Data & Move & Bt).
   destruct (lin3i48_shape.info_shape k b v _ z R U Kz X3 T3 F4 Ab Data) as (w & Full & St & EU). rewrite EU in Bt.
   destruct (zero_turn w R mid Bt) as (e & q' & Go & Q & At).
   destruct (lin3xs6_z_v14_face.top_any n z q' Kz Zb Q) as (Q1 & Q2 & Uq & Room).
   pose proof (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Go) as Run1.
   destruct (lin3xs6_z_v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) b v _ w R q' 3 e Kz N4 ltac:(lia)
     Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (lin3v14_face.end_any n z q' b v _ Kz Z1 Q Bv) Cap
     (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx').
   exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx'].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3i14_f49_tail.entry_return_v n true u _ _ z Inner src W EP') as (c & R & U & site & mid & P & _ & _ & _ & _ & Data & Move & Bt).
   destruct (lin3i48_level.info_shape_ice k u _ z R U Kz X3 T3 F4 Ab Data) as (w & Full & St & EU). rewrite EU in Bt.
   destruct (zero_turn w R mid Bt) as (e & q' & Go & Q & At).
   destruct (lin3xs6_z_v14_face.top_any n z q' Kz Zb Q) as (Q1 & Q2 & Uq & Room).
   pose proof (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Go) as Run1.
   assert (U1:1<=u) by (unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af;clear - Af;lia).
   destruct (lin3i21_kind.ice_rear_any u _ k z R U1 Kz St) as (p & Wp & Sf).
   destruct (lin3xs6_z_v11_rear.top_next_regularA (13+Z.of_nat z) M n z (S z) (Wk (S n) (S z)) w R q' 3 e Kz ltac:(lia)
     Full Q1 Q2 Uq Room (lin3v14_face.end_ice_any n z q' u p R Kz Z1 Q Af Wp Sf) Cap
     (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx').
   exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx'].
Qed.
End Step.
