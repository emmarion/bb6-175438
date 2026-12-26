From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3e715_saved lin3e716_iter lin3e786_switch lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i08_join lin3i08_pass lin3i08_root lin3i16_three lin3i22_rear lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v05_step lin3v08_fold lin3v08_size lin3v10_fold lin3v14_face.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e91_chain lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e221_blocks lin3e786_switch lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e700_space lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3v14_face.stopPass.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Definition qeCrossP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+2*PK k+6+turnsLeft m (S (18+4*q))*(PK k+3)+(3+2*(q+2)).
Definition qeCrossF n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 2*PK k+7+turnsLeft m (S (18+4*q))*(PK k+3)+twoExtra (S (S (3+2*q))).
Definition rootF n : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3e695_law.rootFirst k C /\ C<=q /\ lin3e786_switch.secondToll k=true /\
 lin3e653_start.horizonX k<=lin3e668_law.finalCall C.
Theorem stop_pass_crossTwo_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 lin3i08_join.trailOK n -> rootF n ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.FE (qeCrossP n) (S q) (mk2 C).
Proof.
 intros m k q C K4 K Stop Tg Tr Rt.
 unfold lin3i08_join.trailOK in Tr. cbv zeta in Tr. destruct Tr as (Room & Count & Ar & Gt & En & U4 & Pos & Jc).
 unfold rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m. subst k. subst q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3i08_root.met_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Stop Ar Gt En U4 Tgs ltac:(rewrite Len;exact Jc)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_face.passed,qeCrossP. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len.
 match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Theorem stop_pass_crossTwo_fold n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) -> (Nat.even u=false -> 0<jj) ->
 rootF n ->
 stopPass n z (lin3e395_band.initial_width m (Fb1R m)) lin3f27_link.FE (qeCrossF n) (S q) (mk2 C).
Proof.
 intros m k q C d j u jj K4 K Stop Tg Room Count Ar Gt En Nen U4 Lim Pos Rt.
 unfold rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 unfold qeCrossF in Lim. cbv zeta in Lim.
 subst m jj u d j. subst k. subst q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3i16_three.three_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Ar Gt En Nen U4 Tgs
   ltac:(rewrite Len;lia)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_face.passed,qeCrossF. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len.
 match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Theorem cross_two_step_pinch n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 lin3i08_join.trailOK n -> rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.FE (qeCrossP n) (S q) (mk2 C) lo hi HI fs -> frontF n z (qeCrossP n) (S q) ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek K4 Z1 Zc Stop Tg Tr Rt Ew Sh Gd Fr Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossTwo_pinch n z K4 ltac:(fold k;lia) Stop Tg Tr Rt) Gd Fr
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
Theorem cross_two_step_fold n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) -> (Nat.even u=false -> 0<jj) ->
 rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.FE (qeCrossF n) (S q) (mk2 C) lo hi HI fs -> frontF n z (qeCrossF n) (S q) ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n m k q C d j u jj Ek K4 Z1 Zc Stop Tg Room Count Ar Gt En Nen U4 Lim Pos Rt Ew Sh Gd Fr Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossTwo_fold n z K4 ltac:(fold k;lia) Stop Tg Room Count Ar Gt En Nen U4 Lim Pos Rt) Gd Fr
   Cap Start Nx).
Qed.
