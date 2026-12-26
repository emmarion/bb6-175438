(* lin3xs6_z_v21_cthree: lin3v21_cthree WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v21_cthree. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e220_choice lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e72_ind lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i18_cap lin3i22_rear lin3i47_metfront lin3xs6_z_i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v08_fold lin3xs6_z_v08_fold lin3v09_site lin3v10_fold lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_size lin3xs6_z_v14_size lin3v21_four lin3xs6_z_v21_four lin3v21_three lin3xs6_z_v21_three lin3v21_threes lin3xs6_z_v21_threes.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e220_choice lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e91_chain lin3e787_stop lin3f01_enter lin3e93_sweep.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3v21_cthree.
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
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3xs6_z_v14_face.stopPass.
Local Notation guardsF := lin3xs6_z_v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Transparent upperP.
Theorem three_reading_pinch_lean n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> leanBandThree n ->
 4<=lin3v08_fold.uT n -> qeTL n+length gs+1<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeTL n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop (Gd & Lh & Lr) U4 Lim Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold qeTL,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (lin3xs6_z_v21_threes.three_exit_pinch_lean n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Gd Lh Lr
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3xs6_z_v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 unfold lin3xs6_z_v04_pass.mergedR in At.
 destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) At) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem stop_pass_crossThree_pinch_lean n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> leanBandThree n ->
 4<=lin3v08_fold.uT n -> qeTL n+j+1<=lin3e714_train.limit (upperP k) ->
 lin3v14_cross.rootF n ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.F1 (qeTL n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Ar U4 Lim Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3xs6_z_v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3v21_four.site_tail_room n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST (proj1 Ar) Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (three_reading_pinch_lean n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3xs6_z_v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Local Transparent upperP.
Theorem front_threeL n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z lin3f27_link.F1 (qeTL n) (S q) h lo hi HI fs -> frontF n z (qeTL n) (S q).
Proof.
 intros k q K Gd.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in K;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 apply (lin3xs6_z_v14_size.front_band n z _ _ h lo hi HI fs (lin3v08_fold.uT n) K Gd);
  try lia; unfold qeTL,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
  subst k q; revert S1 EP;
  generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(lin3v08_fold.uT n*(PK (level n)+3));
  intros lp vX S1 EP; lia.
Qed.
Local Opaque upperP.
Theorem cross_three_pinch_lean n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=CrossThree -> leanBandThree n -> 4<=lin3v08_fold.uT n ->
 qeTL n+j+1<=lin3e714_train.limit (upperP k) ->
 lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.F1 (qeTL n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Ar U4 Lim Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 exact (lin3xs6_z_v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossThree_pinch_lean n z K4 ltac:(fold k;lia) Stop Ar U4 Lim Rt) Gd
   (front_threeL n z _ lo hi HI fs Ek Gd)
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
