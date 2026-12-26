From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e584_row lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e787_stop lin3e83_law lin3f01_guard lin3f01_site lin3f16_older lin3f27_fold lin3f27_link lin3i09_gate lin3i09_last lin3i22_rear lin3i42_link lin3i48_shape lin3r_rules lin3v05_end lin3v05_front lin3v06_coarse lin3v14_cross lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_occrow lin3x05_case lin3x05_cross lin3x05_face lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x05_slot.
From L3 Require lin3w48_c_w16_fold lin3xm8_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e700_space.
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
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e221_blocks lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e700_space lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation slots := lin3e720_land.slots.
Local Open Scope nat_scope.
(* lin3xm8_facts: lin3w48_c_w16_fold.stop_facts without R <= 15/4: gates, room, turn count and the saved marker need only the stop CrossTwo. *)
Theorem two_facts n z : let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 k=z+7 -> lin3e787_stop.chooseStop k q=CrossTwo ->
 partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) /\ enables k j d /\ 4<=turnsLeft m (S (18+4*q)) /\
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q.
Proof.
 intros m k q d j Kz Stop. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 split;[exact Room|]. split;[exact Cnt|].
 split;[exact (lin3i09_gate.gates_last k K)|]. split;[exact (lin3i09_gate.enables_two k K Stop)|].
 split.
 - assert (N:n=z+3) by (unfold k,level in Kz;lia).
   destruct (lin3v05_front.cnt_closed m) as [C1 _].
   pose proof (lin3v06_coarse.dates_digits n z Kz) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
   destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
   + clear. lia.
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (S (18+4*q))). clear. intros. lia.
 - apply (lin3i09_last.two_marker k q K eq_refl).
   unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption.
Qed.
