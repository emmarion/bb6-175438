(* lin3xs6_z_v14_twin: lin3v14_twin WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v14_twin. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e72_ind lin3e787_site lin3e787_visit lin3e91_chain lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i18_cap lin3i22_rear lin3i47_metfront lin3xs6_z_i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_pinchs lin3xs6_z_v14_pinchs lin3v14_size lin3xs6_z_v14_size.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest.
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
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e787_visit.
From L3 Require Import lin3e223_place lin3e35_kap lin3e705_end lin3e787_site lin3e91_chain.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e787_site lin3e716_iter lin3e712_rest.
From L3 Require Import lin3v14_twin.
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
Local Opaque lastTurn lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3xs6_z_v14_face.stopPass.
Local Notation guardsF := lin3xs6_z_v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Transparent upperP.
Theorem pinch_two_reading n U (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3v04_band.fullBand k q -> 4<=lin3v08_fold.uT n -> siteAt n U src ->
 qeMP n+j+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) (frMP n) (qeMP n+j)) (den (lastRear k U)) dst.
Proof.
 cbv zeta. intros K4 K7 B U4 Site Lim Pos.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold frMP,qeMP,lin3v08_fold.uT in *. cbv zeta in *.
 pose proof (lin3xs6_z_v14_pinchs.pinch_full_band_pass n U src) as X. cbv zeta in X.
 destruct (X K4 K7 B U4 Site) as (mid & Run & At). clear X.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 rewrite <-Len in Lim,Pos|-*.
 match type of At with lin3i03_meter.metAt _ _ (lin3xs6_z_v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));cbn [negb];intros At Lim Pos.
 - unfold lin3xs6_z_v04_pass.mergedR in At.
   destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in Pos;lia|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
   unfold lin3xs6_z_v04_pass.mergedR in At.
   assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   destruct (lin3xs6_z_i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
   destruct (lin3xs6_z_i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
   unfold S0 in Pa2.
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   match goal with |- context[lin3xs6_z_h97_link.frontS _ _ _ ?a] =>
     match type of Pa2 with lin3xs6_z_i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
   exact Pa2.
Qed.
Theorem stop_pass_mergeTwo_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3v04_band.fullBand k q -> 4<=lin3v08_fold.uT n -> lin3v14_cross.rootF n ->
 qeMP n+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) (frMP n) (qeMP n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K B U4 Rt Lim Pos.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 unfold lin3xs6_z_v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 k U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (pinch_two_reading n U c K4 K B U4 Site Lim Pos) as (mid & Run & At).
 exists mid. split;[exact Run|]. unfold lin3xs6_z_v14_face.passed. cbv zeta. subst m j. subst k. subst q C.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 replace (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (rootDate (level n))
   (mk2 (rootDate (level n))) (S (lastTurn (level n)-rootDate (level n))))
  with (wideMarker (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (lastTurn (level n)));[exact At|].
 unfold lin3e716_iter.savedCount.
 replace (rootDate (level n)+(lastTurn (level n)-rootDate (level n))) with (lastTurn (level n)) by lia. reflexivity.
Qed.
Theorem front_mergeP n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z (frMP n) (qeMP n) (S q) h lo hi HI fs -> frontF n z (qeMP n) (S q).
Proof.
 intros k q K Gd.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in K;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 apply (lin3xs6_z_v14_size.front_band n z _ _ h lo hi HI fs (lin3v08_fold.uT n) K Gd);
  try lia; unfold qeMP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
  subst k q; revert S1 EP;
  generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(lin3v08_fold.uT n*(PK (level n)+3));
  intros lp vX S1 EP; destruct (Nat.even (lin3v08_fold.uT n)); lia.
Qed.
Theorem merge_two_pinch_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3v04_band.fullBand k q -> 4<=lin3v08_fold.uT n -> lin3v14_cross.rootF n ->
 qeMP n+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z (frMP n) (qeMP n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc B U4 Rt Lim Pos Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 exact (lin3xs6_z_v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_mergeTwo_pinch n z K4 ltac:(fold k;lia) B U4 Rt Lim Pos) Gd
   (front_mergeP n z _ lo hi HI fs Ek Gd)
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
