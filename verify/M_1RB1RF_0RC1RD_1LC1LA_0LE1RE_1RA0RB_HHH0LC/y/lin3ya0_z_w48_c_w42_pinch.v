(* lin3ya0_z_w48_c_w42_pinch: lin3w48_c_w42_pinch, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e787_stop lin3e83_law lin3f01_guard lin3f27_link lin3xs6_z_f27_link lin3i09_last lin3i22_rear lin3r_rules lin3v05_end lin3v10_gen lin3v15_turn lin3xs6_z_v15_turn lin3v16_cthree lin3xs6_z_v16_cthree lin3w11_size lin3xs6_z_w11_size lin3w15_turn lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w31_pinch lin3ya0_z_w48_c_w31_pinch.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e668_law lin3e671_law.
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
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e83_law lin3e787_stop.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w42_pinch.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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
Local Open Scope nat_scope.
Theorem pinch_three_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Ar First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3i09_last.two_marker k q K eq_refl (lin3w15_turn.five_three k q Stop)) as Lq. cbv zeta in Lq.
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 refine (lin3xs6_z_v16_cthree.cross_three_pinch_all n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg Ar (lin3v15_turn.turns_four_any n z Kz)
   (lin3xs6_z_w11_size.pinch_room n z Kz) (fun _=>Lq) _
   (lin3ya0_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First)) (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (lin3ya0_z_w48_c_w31_pinch.pinch_guards_any n z X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) Start Nx).
 exact (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K)))).
Qed.
End WidthS.
