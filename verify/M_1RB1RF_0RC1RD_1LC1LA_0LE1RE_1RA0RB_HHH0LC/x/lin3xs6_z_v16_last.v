(* lin3xs6_z_v16_last: lin3v16_last WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v16_last. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e196_train lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3i08_pass lin3xs6_z_i08_pass lin3i18_cap lin3i22_rear lin3i48_level lin3r_rules lin3v05_end lin3v05_step lin3v08_fold lin3xs6_z_v08_fold lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v16_four lin3xs6_z_v16_four lin3v16_modes lin3xs6_z_v16_modes.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e91_chain lin3e699_guard.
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
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e223_place lin3e35_kap lin3e91_chain lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e91_chain.
From L3 Require Import lin3v16_last.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Theorem last_crossFour_pinch n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_site.tailGuard n q CrossFour ->
 lin3f01_guard.tailArith k q CrossFour -> 4<=lin3v16_four.uFour n ->
 lin3v16_four.qeFourP n+j<=lin3e714_train.limit (upperP k) ->
 lastPass n (lin3i08_pass.startMeter m (Fb1R m)) (lin3f27_link.F1) (lin3v16_four.qeFourP n).
Proof.
 intros m k q j K4 K Stop Tg Ar U4 Lim. subst m j. subst k. subst q.
 unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3xs6_z_v16_four.four_reading_pinch n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 rewrite <-Len. exact At.
Qed.
Theorem last_crossOne_pinch n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_site.tailGuard n q CrossOne ->
 lin3f01_guard.tailArith k q CrossOne -> 4<=lin3v16_modes.uOne n ->
 lin3v16_modes.qeOneP n+j<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v16_modes.uOne n)=false -> 0<j) ->
 lastPass n (lin3i08_pass.startMeter m (Fb1R m)) (lin3v16_modes.frOneP n) (lin3v16_modes.qeOneP n).
Proof.
 intros m k q j K4 K Stop Tg Ar U4 Lim Pos. subst m j. subst k. subst q.
 unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3xs6_z_v16_modes.one_reading_pinch n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 rewrite <-Len. exact At.
Qed.
Theorem cross_four_pinch_empty n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_site.tailGuard n q CrossFour ->
 lin3f01_guard.tailArith k q CrossFour -> 4<=lin3v16_four.uFour n ->
 lin3v16_four.qeFourP n+j<=lin3e714_train.limit (upperP k) -> lin3v15_faceg.rootE n ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 lin3xs6_z_v15_faceg.guardsFG n z lin3f27_link.F1 (lin3v16_four.qeFourP n) (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C))
   lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Tg Ar U4 Lim Rt Ew Sh Gd Start Nx.
 assert (K:7<=k) by lia.
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 destruct (band_fourP n K) as (V1 & V2 & QL & QH).
 exact (lin3xs6_z_v15_last.empty_step n0 z _ _ _ (lin3v16_four.uFour n) src lo hi HI fs Ek Z1 Zc
   (last_crossFour_pinch n K4 K Stop Tg Ar U4 Lim) Rt Ew Sh Gd V1 V2 QL QH
   (lin3v05_end.cap_step n (S z) ltac:(unfold k,level in Ek;lia) O) Start Nx).
Qed.
