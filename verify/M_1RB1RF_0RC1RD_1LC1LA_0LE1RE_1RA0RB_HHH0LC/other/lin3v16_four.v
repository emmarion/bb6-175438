From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e72_ind lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_meter lin3i05_law lin3i08_pass lin3i18_cap lin3i22_rear lin3i44_pass lin3i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v05_step lin3v08_fold lin3v10_fold lin3v14_cross lin3v14_face lin3v14_size lin3v16_fold4 lin3v16_pinch4.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3v14_face.stopPass.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Lemma turns_any n x :
 let q:=lastTurn (level n) in let v:=turnsLeft (S n) (18+4*q+x) in
 x<=3 -> lin3v08_fold.uT n<=v+1 /\ v<=lin3v08_fold.uT n+2.
Proof.
 cbv zeta. intro X. unfold lin3v08_fold.uT,lin3e705_end.turnsLeft.
 generalize (cntA (S n) false),(lin3e705_end.leftCount (S n)),(lastTurn (level n)). intros c l q.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+2)-l) 2) as E1.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2 ltac:(lia)) as E2.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+x)-l) 2) as E3.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+x)-l) 2 ltac:(lia)) as E4.
 revert E1 E2 E3 E4.
 generalize ((c-2*(18+4*q+2)-l)/2),((c-2*(18+4*q+2)-l) mod 2),((c-2*(18+4*q+x)-l)/2),((c-2*(18+4*q+x)-l) mod 2).
 intros. lia.
Qed.
Definition uFour n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+3).
Definition qeFourP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+4*PK k+11+uFour n*(PK k+3)+S (S (3+2*(q+2))).
Local Transparent upperP.
Theorem four_reading_pinch n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_guard.tailArith k q CrossFour ->
 4<=uFour n -> qeFourP n+length gs<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeFourP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim (h & a & t & g & R & TD & _ & At).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 pose proof TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. destruct TDm as (Hh & _).
 unfold uFour in U4. unfold qeFourP,uFour in *. cbv zeta in *.
 replace (18+4*lastTurn (level n)+3) with h in * by lia.
 destruct (lin3v16_pinch4.met_four_word n (lastTurn (level n)) rear (Fb1R (S n)) h a t g R src Ev Two K7
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) eq_refl Stop Ar U4 TD At) as (mid & Run & Ht & En).
 rewrite Ht in En.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 match type of En with lin3i44_pass.enteredM _ _ _ ?a _ _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem stop_pass_crossFour_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_site.tailGuard n q CrossFour ->
 lin3f01_guard.tailArith k q CrossFour -> 4<=uFour n ->
 qeFourP n+j<=lin3e714_train.limit (upperP k) -> lin3v14_cross.rootF n ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.F1 (qeFourP n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Tg Ar U4 Lim Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (four_reading_pinch n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Theorem front_fourP n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z lin3f27_link.F1 (qeFourP n) (S q) h lo hi HI fs -> frontF n z (qeFourP n) (S q).
Proof.
 intros k q K Gd. destruct (turns_any n 3 ltac:(lia)) as [T1 T2]. cbv zeta in T1,T2. fold (uFour n) in T1,T2.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in K;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 apply (lin3v14_size.front_band n z _ _ h lo hi HI fs (uFour n) K Gd);
  try lia; unfold qeFourP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
  subst k q; revert S1 EP;
  generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(uFour n*(PK (level n)+3));
  intros lp vX S1 EP; lia.
Qed.
Theorem cross_four_pinch_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_site.tailGuard n q CrossFour ->
 lin3f01_guard.tailArith k q CrossFour -> 4<=uFour n ->
 qeFourP n+j<=lin3e714_train.limit (upperP k) -> lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.F1 (qeFourP n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Tg Ar U4 Lim Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossFour_pinch n z K4 ltac:(fold k;lia) Stop Tg Ar U4 Lim Rt) Gd
   (front_fourP n z _ lo hi HI fs Ek Gd)
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
Definition qeFourF n : nat :=
 let k:=level n in let q:=lastTurn k in
 4*PK k+12+uFour n*(PK k+3)+S (S (3+2*(q+2))).
Local Transparent upperP.
Theorem four_reading_fold n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_guard.tailArith k q CrossFour ->
 4<=uFour n -> qeFourF n+length gs<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeFourF n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Ts.
 unfold uFour in U4. unfold qeFourF,uFour in *. cbv zeta in *.
 destruct (lin3v16_fold4.four_exit_fold n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Ar
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & En).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 match type of En with lin3i44_pass.enteredM _ _ _ ?a _ _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem front_fourF n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z lin3f27_link.F1 (qeFourF n) (S q) h lo hi HI fs -> frontF n z (qeFourF n) (S q).
Proof.
 intros k q K Gd. destruct (turns_any n 3 ltac:(lia)) as [T1 T2]. cbv zeta in T1,T2. fold (uFour n) in T1,T2.
 apply (lin3v14_size.front_band n z _ _ h lo hi HI fs (uFour n) K Gd);
  try lia; unfold qeFourF; cbv zeta; subst k q; lia.
Qed.
