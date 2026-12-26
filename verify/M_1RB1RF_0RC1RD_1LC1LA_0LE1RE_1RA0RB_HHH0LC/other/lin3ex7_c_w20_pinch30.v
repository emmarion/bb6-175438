From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e257_measured lin3e259_index lin3e35_kap lin3e504_hist lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e707_train lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_fold lin3ex7_c_w18_pinch lin3ex7_pow lin3f01_guard lin3f16_older lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i48_shape lin3r_rules lin3v05_end lin3v10_gen lin3v14_cross lin3v14_face lin3v14_size lin3w11_size lin3w12_guards.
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
From L3 Require Import lin3e35_kap.
Import ListNotations.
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
From L3 Require Import lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop.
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
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation FE := lin3f27_link.FE.
Local Open Scope nat_scope.
Theorem trail_two n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo -> lin3i08_join.trailOK n.
Proof.
 intros k q Kz Stop Ar.
 destruct (lin3ex7_c_w16_fold.stop_facts n z Kz Stop Ar) as (_ & Room & Cnt & Gt & En & _ & U4 & Lq).
 unfold lin3i08_join.trailOK. cbv zeta. fold k. fold q.
 split;[exact Room|]. split;[exact Cnt|]. split;[exact Ar|]. split;[exact Gt|]. split;[exact En|]. split;[exact U4|]. split;[intros _;exact Lq|].
 pose proof (lin3w11_size.wide_half (lowD k 3) (lin3e504_hist.due k 0) q) as W. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 pose proof (Nat.Div0.mul_div_le q 2) as Q. unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r.
 revert W Ls Q. generalize (wideMarker (lowD k 3) (lin3e504_hist.due k 0) q) (q/2) (P0K k). clearbody q. clear. intros j h p W Ls Q. nia.
Qed.
Theorem first_guards_pinch n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=lin3v14_cross.qeCrossP n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3v14_face.guardsF n z FE qe (S q) (lin3e259_index.markerAt 2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C qe gr gs K Kz EX EF T Fl First Big Lq.
 destruct (lin3ex7_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 apply (lin3w12_guards.guards_free n z FE qe (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z) Kz First Big Lq).
 - discriminate.
 - refine (lin3w11_size.stop_sizes n z qe (S (18+4*q)) (S q) Kz _ (conj (le_n _) (le_S _ _ (le_n _))) _ _).
   + fold k q. clear. lia.
   + unfold qe,lin3v14_cross.qeCrossP. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia.
   + unfold qe,lin3v14_cross.qeCrossP. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia.
 - fold k C. rewrite Fr. exact (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f).
 - apply lin3ex7_c_w13_fold.last_front. exact Fl.
Qed.
Theorem pinch_two_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Ar First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 destruct (lin3ex7_c_w16_fold.stop_facts n z Kz Stop Ar) as (Tg & _ & _ & _ & _ & _ & _ & Lq).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 exact (lin3v14_size.cross_two_pinch_all n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg (trail_two n z Kz Stop Ar)
   (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K))))
   (lin3ex7_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First))
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (first_guards_pinch n z X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) Start Nx).
Qed.
End WidthS.
