From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e456_mar lin3e504_hist lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w18_pinch lin3ex7_pow lin3f01_guard lin3f27_fold lin3f27_link lin3i22_rear lin3i48_shape lin3r_rules lin3v05_end lin3v08_fold lin3v10_gen lin3v14_face lin3v14_twin lin3v15_turn lin3v16_modes lin3w11_size lin3w12_guards lin3w23_marker.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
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
From L3 Require Import lin3e35_kap lin3e223_place.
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
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop.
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
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Notation uOne := lin3v16_modes.uOne.
Local Notation qeOneP := lin3v16_modes.qeOneP.
Local Open Scope nat_scope.
Lemma one_count n : lin3v08_fold.uT n<=uOne n<=2+lin3v08_fold.uT n.
Proof.
 unfold uOne,lin3v16_modes.uOne,lin3v08_fold.uT,lin3e705_end.turnsLeft. cbv zeta. generalize (lastTurn (level n)) (cntA (S n) false) (lin3e705_end.leftCount (S n)). intros q c l.
 split.
 - apply Nat.Div0.div_le_mono. lia.
 - pose proof (Nat.Div0.div_mod (c-2*(18+4*q)-l) 2) as A. pose proof (Nat.Div0.div_mod (c-2*(18+4*q+2)-l) 2) as B.
   pose proof (Nat.mod_upper_bound (c-2*(18+4*q)-l) 2). pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2). lia.
Qed.
Lemma one_turns n z : level n=z+7 -> 4<=uOne n.
Proof. intro K. pose proof (lin3v15_turn.turns_four_any n z K). pose proof (one_count n). lia. Qed.
Lemma one_room n z : level n=z+7 -> let k:=level n in let q:=lastTurn k in
 qeOneP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k).
Proof.
 intros K k q. pose proof (lin3w11_size.pinch_room n z K) as R. cbv zeta in R. fold k q in R. destruct (one_count n) as (_ & U).
 assert (A:qeOneP n<=lin3v14_twin.qeMP n).
 { unfold qeOneP,lin3v16_modes.qeOneP,lin3v14_twin.qeMP. cbv zeta. fold k. fold q. revert U. generalize (uOne n) (lin3v08_fold.uT n) (PK k) (lin3e456_mar.sweep_size (S n)).
   clear. intros a b p s U. pose proof (Nat.mul_le_mono_r a (2+b) (p+3) U) as M. rewrite Nat.mul_add_distr_r in M. destruct (Nat.even b);lia. }
 lia.
Qed.
Theorem first_guards_one n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=qeOneP n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3v14_face.guardsF n z (lin3v16_modes.frOneP n) qe (S q) (lin3e259_index.markerAt 2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C qe gr gs K Kz EX EF T Fl First Big Lq.
 destruct (lin3ex7_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 apply (lin3w12_guards.guards_free n z (lin3v16_modes.frOneP n) qe (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z) Kz First Big Lq).
 - unfold lin3v16_modes.frOneP. destruct (Nat.even _);discriminate.
 - refine (lin3w11_size.stop_sizes n z qe (18+4*q) (S q) Kz _ (conj (le_n _) (le_S _ _ (le_n _))) _ _).
   + fold k q. clear. lia.
   + unfold qe,lin3v16_modes.qeOneP,lin3v16_modes.uOne. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (18+4*q)*(PK k+3)). clear. intros. lia.
   + unfold qe,lin3v16_modes.qeOneP,lin3v16_modes.uOne. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (18+4*q)*(PK k+3)). clear. intros. lia.
 - fold k C. rewrite Fr. exact (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f).
 - apply lin3ex7_c_w13_fold.last_front. exact Fl.
Qed.
Theorem pinch_one_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z -> (64<=pK k)%Z ->
 lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_guard.tailArith k q CrossOne ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Pk Stop Ar First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lq. fold q in Lq.
 pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 exact (lin3v16_modes.cross_one_pinch_all n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg Ar (one_turns n z Kz) (one_room n z Kz) (fun _=>Lq)
   (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K))))
   (lin3ex7_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First))
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (first_guards_one n z X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) Start Nx).
Qed.
End WidthS.
