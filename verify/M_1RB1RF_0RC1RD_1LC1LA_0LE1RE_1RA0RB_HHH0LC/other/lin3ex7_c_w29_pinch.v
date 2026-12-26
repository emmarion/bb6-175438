From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e699_guard lin3e716_iter lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_fold lin3ex7_c_w24_fold lin3ex7_c_w27_pinch lin3ex7_pow lin3f01_guard lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i48_shape lin3i49_form lin3r_rules lin3v05_end lin3v10_gen lin3v15_empty lin3v15_faceg lin3v15_last lin3v16_four lin3v16_last lin3w03_size lin3w11_size lin3w23_marker.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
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
From L3 Require Import lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation F1 := lin3f27_link.F1.
Local Notation qeFourP := lin3v16_four.qeFourP.
Local Open Scope nat_scope.
Lemma grow_next d r C q : S C<q -> lin3f27_link.rowGrow d r (S C) (S q)<=lin3f27_link.rowGrow d r C (S q)+1.
Proof.
 intro Cq. unfold lin3f27_link.rowGrow.
 replace (S q-S C) with (S (q-S C)) by (clear - Cq;lia).
 replace (S q-C) with (S (S (q-S C))) by (clear - Cq;lia).
 cbn [lin3e716_iter.savedCount].
 replace (S C+(q-S C)) with q by (clear - Cq;lia).
 replace (C+S (q-S C)) with q by (clear - Cq;lia).
 pose proof (Nat.div_mod_eq C 2) as E1. pose proof (Nat.div_mod_eq (S C) 2) as E2.
 pose proof (Nat.mod_upper_bound C 2 ltac:(clear;lia)) as E3. pose proof (Nat.mod_upper_bound (S C) 2 ltac:(clear;lia)) as E4.
 rewrite (Nat.mul_succ_l (S (q-S C))).
 set (w:=S (q-S C)*(dP d+3)). clearbody w. set (j:=wideMarker d r q). clearbody j. set (p:=dP d). clearbody p.
 set (a1:=C/2) in *. set (a2:=S C/2) in *. set (b1:=C mod 2) in *. set (b2:=S C mod 2) in *. clearbody a1 a2 b1 b2.
 clear - E1 E2 E3 E4. lia.
Qed.
Theorem empty_guards_four_p n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=qeFourP n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S C) (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 lin3e670_initial.rootEmpty k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3v15_faceg.guardsFG n z F1 qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (lin3e259_index.markerAt 2 C)) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C qe gr gs K Kz EX EF T Fl Em Big Lq.
 destruct (lin3v15_empty.empty_layers k K Lq Em) as (Cq & _). fold C q in Cq.
 assert (Fr:exists f,lin3i42_link.botG (lin3f27_link.FE,3) (lin3v15_empty.emptySlot k)=(f,3)).
 { destruct (lin3v15_empty.empty_slots k K Em ltac:(clear - Big K;fold C;lia)) as (_ & [(_ & E)|(_ & E)]);eexists;exact E. }
 destruct Fr as (f & Fr).
 destruct (lin3ex7_c_w27_pinch.four_window_p n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3w11_size.stop_sizes n z qe (18+4*q+3) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _))) W1 W2) as (S1 & S2 & _).
 cbv zeta in S1,S2. fold k in S1,S2. fold q C in S1,S2. fold gs in S2.
 pose proof (grow_next (lowD k 3) (lin3e504_hist.due k 0) C q Cq) as Gn. fold gr in Gn.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Ed:dP (lowD k 3)=upperP k) by exact (lin3i08_join.root_scale k).
 apply (lin3v15_last.guards_empty n z F1 qe);fold k C q.
 - exact K.
 - exact Em.
 - exact Big.
 - exact Lq.
 - discriminate.
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed. fold gr. clear - S2 Lu Gn. lia.
 - fold gr. rewrite Fr. unfold lin3v15_last.rowsG. cbv zeta. fold k gs. split;[|split;[|split]].
   + apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f)).
     * rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     * fold gs. pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM Gn. lia.
   + apply le_n.
   + clear - S1. lia.
   + apply lin3ex7_c_w13_fold.last_front. exact Fl.
Qed.
Theorem pinch_four_empty_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z -> (64<=pK k)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_guard.tailArith k q CrossFour ->
 lin3e670_initial.rootEmpty k C -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb P64 Stop Ar Em Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 destruct (lin3v15_empty.empty_layers k K Lq Em) as (Cq & _). fold C q in Cq.
 pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 destruct (lin3ex7_c_w27_pinch.four_window_p n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3ex7_c_w16_fold.occ_sizes n z _ (18+4*q+3) Kz ltac:(fold k q;clear;lia) W1 W2) as (_ & _ & _ & Lim). fold k q in Lim.
 exact (lin3v16_last.cross_four_pinch_empty n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg Ar (lin3ex7_c_w24_fold.turns_four3 n z Kz) (Nat.le_trans _ _ _ (Nat.le_add_r _ 2) Lim)
   (conj Em (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K))))
   (lin3ex7_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_intror (or_intror Em)))
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (empty_guards_four_p n z X F U2 U3 U4 us K Kz EX EF T Fl Em Big Lq) Start Nx).
Qed.
End WidthS.
