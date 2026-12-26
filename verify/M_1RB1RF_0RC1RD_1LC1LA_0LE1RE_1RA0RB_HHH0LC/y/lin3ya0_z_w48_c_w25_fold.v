(* lin3ya0_z_w48_c_w25_fold: lin3w48_c_w25_fold, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e257_measured lin3e259_index lin3e35_kap lin3e456_mar lin3e504_hist lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e83_law lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3i48_shape lin3r_rules lin3v05_end lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v10_gen lin3v14_face lin3xs6_z_v14_face lin3v15_last lin3xs6_z_v15_last lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3w48_c_w16_merge lin3ya0_z_w48_c_w16_merge lin3w48_c_w18_pinch lin3ya0_z_w48_c_w18_pinch.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e83_law lin3e35_kap.
From L3 Require Import lin3e504_hist.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w25_fold.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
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
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ya0_z_w48_c_w12_level.levelT.
Local Notation uT := lin3v08_fold.uT.
Local Notation qeT := lin3v08_fold.qeT.
Local Open Scope nat_scope.
Theorem first_guards_merge n z full X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=qeT n full in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3xs6_z_v14_face.guardsF n z (lin3v08_fold.frT n full) qe (S q) (lin3e259_index.markerAt 2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C qe gr gs K Kz EX EF T Fl First Big Lq.
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 destruct (band_window n full) as (W1 & W2). cbv zeta in W1,W2.
 apply (lin3xs6_z_w12_guards.guards_free n z (lin3v08_fold.frT n full) qe (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z) Kz First Big Lq).
 - unfold lin3v08_fold.frT. destruct (full && Nat.even (uT n))%bool;discriminate.
 - exact (lin3xs6_z_w11_size.stop_sizes n z qe (18+4*q+2) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _))) W1 W2).
 - fold k C. rewrite Fr. exact (lin3ya0_z_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f).
 - apply lin3w48_c_w13_fold.last_front. exact Fl.
Qed.
Theorem fold_merge_first_step n0 z (full:bool) (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3v08_fold.bandT k q full ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb B First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w48_c_w16_merge.band_marker k q full K eq_refl B) as Lq.
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (N:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 destruct (band_window n full) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ (18+4*q+2) Kz ltac:(fold k q;clear;lia) W1 W2) as (_ & _ & _ & Lim). fold k q in Lim.
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[exact N|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 refine (lin3xs6_z_v15_last.first_step n0 z _ _ _ (uT n) src _ _ _ _ Kz Z1 Zb
   (lin3xs6_z_v15_last.last_mergeTwo_fold n full K4 K B _ Lq)
   (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K))))
   (lin3ya0_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First))
   (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (first_guards_merge n z full X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) (Nat.le_add_r _ 2) (Nat.le_add_r _ 2) _ _ Cap Start Nx).
 - fold k q. revert Lim. clear. intro. lia.
 - fold n k q. unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k q. generalize (uT n*(PK k+3)). intro x.
   destruct full;destruct (Nat.even (uT n));clear;lia.
 - fold n k q. unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k q. generalize (uT n*(PK k+3)). intro x.
   destruct full;destruct (Nat.even (uT n));clear;lia.
Qed.
End WidthS.
