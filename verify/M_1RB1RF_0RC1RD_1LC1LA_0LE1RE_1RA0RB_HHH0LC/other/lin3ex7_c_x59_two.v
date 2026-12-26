From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e196_train lin3e212_short lin3e221_loop lin3e35_kap lin3e456_mar lin3e56_memo lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e72_ind lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w16_fold lin3ex7_c_w17_rest lin3ex7_c_w18_low lin3ex7_c_w18_pinch lin3ex7_c_w20_pinch30 lin3ex7_pow lin3f01_guard lin3f27_link lin3i18_cap lin3i22_rear lin3i48_level lin3r_rules lin3v05_end lin3v05_step lin3v14_cross lin3v14_face lin3v14_size lin3v15_last lin3v18_facew lin3w11_size lin3w12_guards.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e668_law lin3e671_law.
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
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation qeCrossP := lin3v14_cross.qeCrossP.
Local Open Scope nat_scope.
Theorem pinch_two_low_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ex7_c_w18_low.oddT k X F U2=true -> lin3ex7_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Ar First Cq Big EX EF To T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 destruct (lin3ex7_c_w16_fold.stop_facts n z Kz Stop Ar) as (Tg & _ & _ & _ & _ & _ & _ & Lq).
 destruct (lin3ex7_c_w18_low.odd_facts k X F U2 K EX EF To) as (E2 & Toll & S2 & _ & Ok & Xm & _).
 destruct (lin3ex7_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 assert (N3:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Odd1:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 assert (Sh:lin3v14_face.shapeF n z).
 { unfold lin3v14_face.shapeF. cbv zeta. fold k.
   destruct (lin3ex7_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & E & O3 & _). destruct (lin3ex7_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & O4 & _).
   split;[exact E|]. split;[exact O3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (lin3ex7_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi))). }
 assert (Ew:lin3i48_level.entryW n z).
 { unfold lin3i48_level.entryW. cbv zeta. fold k. split;[exact (lin3ex7_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 T)|]. split;[exact S2|exact (or_introl First)]. }
 pose proof (lin3ex7_c_w18_pinch.rows_low k z X F U2 U3 U4 us f K Kz EX EF To T) as Rows. rewrite <-Fr in Rows.
 assert (Sz:=lin3w11_size.stop_sizes n z (qeCrossP n) (S (18+4*q)) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _)))
   ltac:(unfold qeCrossP;cbv zeta;fold k;fold q;generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3));clear;intros;lia)
   ltac:(unfold qeCrossP;cbv zeta;fold k;fold q;generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3));clear;intros;lia)).
 assert (Gd:=lin3ex7_c_w18_pinch.guards_low n z lin3f27_link.FE (qeCrossP n) _ Kz First Big Lq ltac:(discriminate) Xm Sz Rows).
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in Kz;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 destruct (lin3v14_size.turns_near n) as (T1 & T2). cbv zeta in T1,T2.
 refine (lin3v18_facew.low_first_step n0 z _ _ _ (turnsLeft (S n) (S (18+4*q))) src _ _ _ _ Kz Z1 Zb
   (lin3v15_last.last_crossTwo_pinch n K4 K Stop Tg (lin3ex7_c_w20_pinch30.trail_two n z Kz Stop Ar))
   (conj First (conj Cq (conj Toll Ok))) Xm Ew Sh (Gd _) _ _ _ _
   (lin3v05_end.cap_step n (S z) N3 Odd1) Start Nx).
 - fold k C. rewrite Fr. rewrite !lin3i48_level.last_cons.
   pose proof (lin3w12_guards.aboveF_last (fun i=>(lin3ex7_c_w12_level.fronts U4 us i,3)) z) as La. cbv beta in La.
   refine (eq_trans (f_equal fst La) _). exact Fl.
 - unfold q,k in *. clear - T1. subst n. lia.
 - unfold q,k in *. clear - T2. subst n. lia.
 - unfold qeCrossP,q,k. cbv zeta. subst n. clear. lia.
 - unfold qeCrossP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
   subst k q; subst n; revert S1 EP; clear;
   generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S (S n0)))),(turnsLeft (S (S n0)) (S (18+4*lastTurn (level (S n0)))));
   intros lp v S1 EP; nia.
Qed.
End WidthS.
