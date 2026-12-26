From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e196_train lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3f01_guard lin3f01_site lin3f27_link lin3i08_pass lin3i18_cap lin3i22_rear lin3r_rules lin3v05_end lin3v05_step lin3v08_fold lin3v16_four lin3w23_marker lin3w48_c_w12_level lin3w48_c_w16_fold lin3w48_c_w24_fold lin3w48_c_w27_pinch lin3x05_case lin3x05_cross lin3x05_last lin3x05_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation lastPassO := lin3x05_pass.lastPassO.
Local Notation uFour := lin3v16_four.uFour.
Local Notation qeFourP := lin3v16_four.qeFourP.
Local Open Scope nat_scope.
Theorem occ_crossFour_pinch n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_site.tailGuard n q CrossFour ->
 lin3f01_guard.tailArith k q CrossFour -> 4<=uFour n ->
 qeFourP n+j<=lin3e714_train.limit (upperP k) ->
 lastPassO n (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.F1 (qeFourP n).
Proof.
 intros m k q j K4 K Stop Tg Ar U4 Lim. subst m j. subst k. subst q.
 unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site.
 pose proof (lin3x05_last.site_tailO n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3v16_four.four_reading_pinch n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 rewrite <-Len. exact At.
Qed.
Theorem occ_pinch_four_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z -> (64<=pK k)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_guard.tailArith k q CrossFour ->
 rootDate k mod 4=3 -> lin3x05_case.lowBand k ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q Kz K4 Z1 Zb P64 Stop Ar M3 Band EX EF T T2 Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 destruct (lin3w48_c_w16_fold.occ_root_from n z X F U2 U3 U4 us K Kz M3 Band Lq EX EF T) as (Rt & Ew).
 destruct (lin3w48_c_w27_pinch.four_window_p n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 assert (Hh:18+4*q<=18+4*q+3<=18+4*q+4) by (clear;lia).
 destruct (lin3w48_c_w16_fold.occ_sizes n z _ (18+4*q+3) Kz Hh W1 W2) as (_ & _ & _ & Lim). fold k q in Lim.
 pose proof (occ_crossFour_pinch n K4 K Stop Tg Ar (lin3w48_c_w24_fold.turns_four3 n z Kz) (Nat.le_trans _ _ _ (Nat.le_add_r _ 2) Lim)) as LP.
 pose proof (lin3w48_c_w16_fold.occ_rowsO n z X F U2 U3 U4 us _ _ K Kz M3 (lin3x05_case.low_four k Band) EX EF T T2 Fl Hh W1 W2) as Rw.
 assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 destruct (lin3v16_four.turns_any n 3 ltac:(lia)) as [V1 V2]. cbv zeta in V1,V2. fold (uFour n) in V1,V2.
 assert (V1':lin3v08_fold.uT n<=uFour n+2) by (clear - V1;lia).
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;clear;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (QW:uFour n*(PK k+3)+2*q+7<=qeFourP n /\ qeFourP n<=uFour n*(PK k+3)+2*q+16*(PK k+3)+40).
 { unfold qeFourP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC. cbv zeta. fold k q in S1,EP|-*.
   revert S1 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(uFour n*(PK k+3)). clear. intros. lia. }
 exact (lin3x05_cross.occ_any_step n0 z _ _ _ (uFour n) src _ _ _ _ Kz Z1 Zb LP ltac:(discriminate) Rt Ew
   (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) Rw
   V1' V2 (proj1 QW) (proj2 QW)
   (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia) O) Start Nx).
Qed.
