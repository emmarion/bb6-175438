From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e36_res lin3e37_lean lin3e395_band lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f27_link lin3h97_link lin3i03_meter lin3i22_rear lin3i44_pass lin3i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v08_fold lin3v08_size lin3v09_head lin3v09_site lin3v10_fold lin3v14_cross lin3v14_face lin3v16_four lin3v21_fold4 lin3v21_fser.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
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
From L3 Require Import lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e787_visit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e223_place lin3e36_res lin3e35_kap lin3e700_space lin3e787_site lin3e91_chain lin3e787_stop lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e716_iter lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3v14_face.stopPass.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation leanGap := lin3v21_fser.leanGap.
Definition leanRoomFour n : Prop :=
 let k:=level n in let q:=lastTurn k in
 (p4 (P0K k)<=Z.of_N (leanGap k (i0K k+(trailIndex k (18+4*q+3)-2)) (S (S (3+2*(q+2)))) (L6K k)))%Z.
Lemma room_of_lean n :
 7<=level n -> leanRoomFour n -> lin3v09_site.roomGuard n (lastTurn (level n)) CrossFour.
Proof.
 intros K H. unfold leanRoomFour,lin3v09_site.roomGuard in *. cbv zeta in *. right.
 pose proof (proj1 (proj2 (lin3e707_token.large_scale (level n) ltac:(lia)))) as Big.
 unfold lin3v09_head.exactRoom. unfold lin3v21_fser.leanGap in H.
 replace (S (S (S (18+4*lastTurn (level n))))) with (18+4*lastTurn (level n)+3) by lia.
 lia.
Qed.
Theorem site_tail_room n U c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 7<=k -> lin3v09_site.roomGuard n q mode -> lin3e787_site.siteAt n U c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (lin3e787_visit.lastRear k U) mode dst.
Proof.
 intros k q mode K Guard (_ & _ & Test & Site).
 exact (lin3v09_site.selected_tail_room n q _ mode c (lin3e700_space.room_to_cross n K)
   (lin3f01_site.last_room n K) Test Guard Site).
Qed.
Local Transparent upperP.
Theorem four_reading_fold_lean n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour -> leanRoomFour n ->
 4<=lin3v16_four.uFour n -> lin3v16_four.qeFourF n+length gs<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (lin3v16_four.qeFourF n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Ts.
 unfold lin3v16_four.uFour in U4. unfold lin3v16_four.qeFourF,lin3v16_four.uFour in *. unfold leanRoomFour in Ar. cbv zeta in *.
 destruct (lin3v21_fold4.four_exit_fold_lean n (lastTurn (level n)) rear src K4 K7 eq_refl Stop (room_of_lean n K7 Ar) Ar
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
Theorem stop_pass_crossFour_fold_lean n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour ->
 leanRoomFour n -> 4<=lin3v16_four.uFour n ->
 lin3v16_four.qeFourF n+j<=lin3e714_train.limit (upperP k) -> lin3v14_cross.rootF n ->
 stopPass n z (lin3e395_band.initial_width m (Fb1R m)) lin3f27_link.F1 (lin3v16_four.qeFourF n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Ar U4 Lim Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (site_tail_room n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST (room_of_lean n K Ar) Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (four_reading_fold_lean n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Theorem cross_four_fold_lean n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour ->
 leanRoomFour n -> 4<=lin3v16_four.uFour n ->
 lin3v16_four.qeFourF n+j<=lin3e714_train.limit (upperP k) -> lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.F1 (lin3v16_four.qeFourF n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Ar U4 Lim Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossFour_fold_lean n z K4 ltac:(fold k;lia) Stop Ar U4 Lim Rt) Gd
   (lin3v16_four.front_fourF n z _ lo hi HI fs Ek Gd) Cap Start Nx).
Qed.
