From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e714_train lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w16_fold lin3ex7_c_w25_fold lin3ex7_pow lin3f01_guard lin3f27_link lin3i09_last lin3i22_rear lin3r_rules lin3v05_end lin3v08_fold lin3v10_gen lin3v15_turn lin3v16_cthree lin3w15_turn.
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
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Open Scope nat_scope.
Theorem fold_three_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Ar First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3i09_last.two_marker k q K eq_refl (lin3w15_turn.five_three k q Stop)) as Lq. cbv zeta in Lq.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 destruct (lin3ex7_c_w25_fold.band_window n true) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3ex7_c_w16_fold.occ_sizes n z _ (18+4*q+2) Kz ltac:(fold k q;clear;lia) W1 W2) as (_ & _ & _ & Lim). fold k q in Lim.
 assert (Lim1:lin3v08_fold.qeT n true+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k)) by (clear - Lim;lia).
 refine (lin3v16_cthree.cross_three_fold_all n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg Ar (lin3v15_turn.turns_four_any n z Kz)
   Lim1 (fun _=>Lq) _
   (lin3ex7_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First)) (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (lin3ex7_c_w25_fold.first_guards_merge n z true X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) Start Nx).
 exact (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K)))).
Qed.
End WidthS.
