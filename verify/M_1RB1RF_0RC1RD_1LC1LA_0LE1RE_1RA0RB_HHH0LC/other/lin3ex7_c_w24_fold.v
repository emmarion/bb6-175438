From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e259_index lin3e35_kap lin3e456_mar lin3e504_hist lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e699_pin lin3e705_end lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_fold lin3ex7_c_w18_pinch lin3ex7_pow lin3f27_fold lin3f27_link lin3i22_rear lin3i48_shape lin3r_rules lin3v05_end lin3v05_front lin3v06_coarse lin3v10_gen lin3v14_face lin3v16_four lin3v21_four lin3w11_size lin3w12_guards lin3w23_marker lin3w24_room.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e699_pin.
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
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_pin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation F1 := lin3f27_link.F1.
Local Notation qeFourF := lin3v16_four.qeFourF.
Local Notation uFour := lin3v16_four.uFour.
Local Open Scope nat_scope.
Theorem turns_four3 n z : level n=z+7 -> 4<=uFour n.
Proof.
 intros Kz0. unfold uFour. set (k:=level n) in *. set (q:=lastTurn k) in *. set (m:=S n) in *.
 assert (N:n=z+3) by (unfold k,level in Kz0;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits n z Kz0) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system n z Kz0) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+4) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (18+4*q+3)) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (18+4*q+3)). clear. intros. lia.
Qed.
Lemma four_window n : let k:=level n in let q:=lastTurn k in let h:=18+4*q+3 in
 PK k+3+turnsLeft (S n) h*(PK k+3)<=qeFourF n /\ qeFourF n<=lin3e456_mar.sweep_size (S n)+4*PK k+11+turnsLeft (S n) h*(PK k+3)+2*q+20.
Proof.
 intros k q h. unfold qeFourF,uFour. cbv zeta. fold k. fold q. fold h. generalize (turnsLeft (S n) h*(PK k+3)). clear. intros. lia.
Qed.
Theorem first_guards_four n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=qeFourF n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3v14_face.guardsF n z F1 qe (S q) (lin3e259_index.markerAt 2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C qe gr gs K Kz EX EF T Fl First Big Lq.
 destruct (lin3ex7_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 destruct (four_window n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 apply (lin3w12_guards.guards_free n z F1 qe (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z) Kz First Big Lq).
 - discriminate.
 - exact (lin3w11_size.stop_sizes n z qe (18+4*q+3) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _))) W1 W2).
 - fold k C. rewrite Fr. exact (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f).
 - apply lin3ex7_c_w13_fold.last_front. exact Fl.
Qed.
Theorem fold_four_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour -> (13*2^pK k<=60*256*1021*1021*lin3e699_pin.measured k q)%Z -> (64<=pK k)%Z ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Edge P64 First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 destruct (four_window n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3ex7_c_w16_fold.occ_sizes n z _ (18+4*q+3) Kz ltac:(fold k q;clear;lia) W1 W2) as (_ & _ & _ & Lim). fold k q in Lim.
 exact (lin3v21_four.cross_four_fold_lean n0 z src _ _ _ _ Kz K4 Z1 Zb Stop (lin3w24_room.lean_room n K Stop Edge) (turns_four3 n z Kz)
   (Nat.le_trans _ _ _ (Nat.le_add_r _ 2) Lim)
   (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K))))
   (lin3ex7_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First))
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (first_guards_four n z X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) Start Nx).
Qed.
End WidthS.
