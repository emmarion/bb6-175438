(* lin3ya0_z_w48_c_w38_pinch: lin3w48_c_w38_pinch, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e196_train lin3e212_short lin3e221_loop lin3e35_kap lin3e456_mar lin3e56_memo lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e72_ind lin3e787_stop lin3e83_law lin3f01_guard lin3f27_link lin3xs6_z_f27_link lin3i18_cap lin3i22_rear lin3i48_level lin3r_rules lin3v05_end lin3v05_step lin3v14_face lin3xs6_z_v14_face lin3v16_last lin3xs6_z_v16_last lin3v16_modes lin3xs6_z_v16_modes lin3v18_facew lin3xs6_z_v18_facew lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w23_marker lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w18_low lin3ya0_z_w48_c_w18_low lin3w48_c_w18_pinch lin3ya0_z_w48_c_w18_pinch lin3w48_c_w23_pinch1 lin3ya0_z_w48_c_w23_pinch1.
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
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w38_pinch.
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
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Notation uOne := lin3v16_modes.uOne.
Local Notation qeOneP := lin3v16_modes.qeOneP.
Local Open Scope nat_scope.
Theorem pinch_one_low_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z -> (64<=pK k)%Z ->
 lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_guard.tailArith k q CrossOne ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ya0_z_w48_c_w18_low.oddT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Pk Stop Ar First Cq Big EX EF To T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lq. fold q in Lq.
 pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 destruct (lin3ya0_z_w48_c_w18_low.odd_facts k X F U2 K EX EF To) as (E2 & Toll & S2 & _ & Ok & Xm & _).
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 assert (N3:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Odd1:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 assert (Sh:lin3v14_face.shapeF n z).
 { unfold lin3v14_face.shapeF. cbv zeta. fold k.
   destruct (lin3ya0_z_w48_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & E & O3 & _). destruct (lin3ya0_z_w48_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & O4 & _).
   split;[exact E|]. split;[exact O3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (lin3ya0_z_w48_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi))). }
 assert (Ew:lin3i48_level.entryW n z).
 { unfold lin3i48_level.entryW. cbv zeta. fold k. split;[exact (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 T)|]. split;[exact S2|exact (or_introl First)]. }
 pose proof (lin3ya0_z_w48_c_w18_pinch.rows_low k z X F U2 U3 U4 us f K Kz EX EF To T) as Rows. rewrite <-Fr in Rows.
 assert (Sz:=lin3xs6_z_w11_size.stop_sizes n z (qeOneP n) (18+4*q) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _)))
   ltac:(unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;cbv zeta;fold k;fold q;generalize (turnsLeft (S n) (18+4*q)*(PK k+3));clear;intros;lia)
   ltac:(unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;cbv zeta;fold k;fold q;generalize (turnsLeft (S n) (18+4*q)*(PK k+3));clear;intros;lia)).
 assert (Gd:=lin3ya0_z_w48_c_w18_pinch.guards_low n z (lin3v16_modes.frOneP n) (qeOneP n) _ Kz First Big Lq
   ltac:(unfold lin3v16_modes.frOneP;destruct (Nat.even _);discriminate) Xm Sz Rows).
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in Kz;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 destruct (lin3w48_c_w23_pinch1.one_count n) as (U1 & U2').
 refine (lin3xs6_z_v18_facew.low_first_step n0 z _ _ _ (uOne n) src _ _ _ _ Kz Z1 Zb
   (lin3xs6_z_v16_last.last_crossOne_pinch n K4 K Stop Tg Ar (lin3w48_c_w23_pinch1.one_turns n z Kz) (lin3ya0_z_w48_c_w23_pinch1.one_room n z Kz) (fun _=>Lq))
   (conj First (conj Cq (conj Toll Ok))) Xm Ew Sh (Gd _) (Nat.le_trans _ _ _ U1 (Nat.le_add_r _ 2)) _ _ _
   (lin3v05_end.cap_step n (S z) N3 Odd1) Start Nx).
 - fold k C. rewrite Fr. rewrite !lin3i48_level.last_cons.
   pose proof (lin3w12_guards.aboveF_last (fun i=>(lin3w48_c_w12_level.fronts U4 us i,3)) z) as La. cbv beta in La.
   refine (eq_trans (f_equal fst La) _). exact Fl.
 - rewrite Nat.add_comm. exact U2'.
 - unfold lin3v16_modes.qeOneP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
   subst k q; subst n; revert S1 EP; clear;
   generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S (S n0)))),(uOne (S n0)*(PK (level (S n0))+3));
   intros lp vX S1 EP; lia.
 - unfold lin3v16_modes.qeOneP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
   subst k q; subst n; revert S1 EP; clear;
   generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S (S n0)))),(uOne (S n0)*(PK (level (S n0))+3));
   intros lp vX S1 EP; lia.
Qed.
End WidthS.
