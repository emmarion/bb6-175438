From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i22_rear lin3i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v04_pass lin3v05_end lin3v05_step lin3v08_fold lin3v08_size lin3v10_fold lin3v14_cross lin3v14_face lin3v14_size lin3v14_twin lin3v16_threes.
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
From L3 Require Import lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3v14_face.stopPass.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Notation frMP := lin3v14_twin.frMP.
Local Notation qeMP := lin3v14_twin.qeMP.
Local Transparent upperP.
Theorem three_reading_pinch n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 4<=lin3v08_fold.uT n -> qeMP n+length gs+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (lin3v08_fold.uT n)=false -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frMP n) (qeMP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v14_twin.frMP,lin3v14_twin.qeMP,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (lin3v16_threes.three_exit_pinch n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Ar
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));cbn [negb];intros At Lim Pos.
 - unfold lin3v04_pass.mergedR in At.
   destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[exfalso;exact (Pos eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
   unfold lin3v04_pass.mergedR in At.
   assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
   destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
   unfold S0 in Pa2.
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
     match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
   exact Pa2.
Qed.
Local Opaque upperP.
Theorem stop_pass_crossThree_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_site.tailGuard n q CrossThree ->
 lin3f01_guard.tailArith k q CrossThree -> 4<=lin3v08_fold.uT n ->
 qeMP n+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 lin3v14_cross.rootF n ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) (frMP n) (qeMP n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Tg Ar U4 Lim Pos Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (three_reading_pinch n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Theorem cross_three_pinch_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_site.tailGuard n q CrossThree ->
 lin3f01_guard.tailArith k q CrossThree -> 4<=lin3v08_fold.uT n ->
 qeMP n+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z (frMP n) (qeMP n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Tg Ar U4 Lim Pos Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossThree_pinch n z K4 ltac:(fold k;lia) Stop Tg Ar U4 Lim Pos Rt) Gd
   (lin3v14_twin.front_mergeP n z _ lo hi HI fs Ek Gd)
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
Local Transparent upperP.
Theorem three_reading_fold n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 4<=lin3v08_fold.uT n -> lin3v08_fold.qeT n true+length gs+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (lin3v08_fold.uT n)=true -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v08_fold.frT,lin3v08_fold.qeT,lin3v08_fold.uT in *. cbv zeta in *. cbn [andb] in *.
 destruct (lin3v16_threes.three_exit_fold n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Ar
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));intros At Lim Pos.
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[exfalso;exact (Pos eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
   unfold lin3v04_pass.mergedR in At.
   assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
   destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
   unfold S0 in Pa2.
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
     match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
   exact Pa2.
 - unfold lin3v04_pass.mergedR in At.
   destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem stop_pass_crossThree_fold n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_site.tailGuard n q CrossThree ->
 lin3f01_guard.tailArith k q CrossThree -> 4<=lin3v08_fold.uT n ->
 lin3v08_fold.qeT n true+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=true -> 0<j) ->
 lin3v14_cross.rootF n ->
 stopPass n z (lin3e395_band.initial_width m (Fb1R m)) (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Tg Ar U4 Lim Pos Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (three_reading_fold n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Theorem front_threeF n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true) (S q) h lo hi HI fs ->
 frontF n z (lin3v08_fold.qeT n true) (S q).
Proof.
 intros k q K Gd.
 apply (lin3v14_size.front_band n z _ _ h lo hi HI fs (lin3v08_fold.uT n) K Gd);
  try lia; unfold lin3v08_fold.qeT; cbv zeta; subst k q; destruct (Nat.even (lin3v08_fold.uT n)); lia.
Qed.
Theorem cross_three_fold_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_site.tailGuard n q CrossThree ->
 lin3f01_guard.tailArith k q CrossThree -> 4<=lin3v08_fold.uT n ->
 lin3v08_fold.qeT n true+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=true -> 0<j) ->
 lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Tg Ar U4 Lim Pos Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossThree_fold n z K4 ltac:(fold k;lia) Stop Tg Ar U4 Lim Pos Rt) Gd
   (front_threeF n z _ lo hi HI fs Ek Gd) Cap Start Nx).
Qed.
