(* lin3xt0_lrest (stage lin3xt0): THE LINE'S ROOT-AND-ROWS PART over a row table given in the link frame (tableLinked), root ordinary or empty.
   rest_links: baseG tab root N (asPass r) and a root that is not lean -> lin3xs4_line.LineRest: any stop part of lin3xs4_line completes it.  The lean root is left out (its rows are read inside lin3x29_sweep). *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_base lin3ex6u_fast lin3ex6u_s_four lin3ex6u_s_lean lin3ex6u_s_lift lin3ex6u_s_pass lin3ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3v20_lfour lin3w10_line lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x03_ltwo lin3x03_mid lin3x07_cross lin3x07_four lin3x07_short lin3x07_site lin3x08_ready lin3x10_leanroot lin3x28_full lin3x31_empty lin3x31_line lin3x32_frame lin3x32_line lin3x32_one lin3x38_three lin3x91_num lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
Local Opaque lin3e671_law.rootDate.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Local Opaque upperP.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation F1 := lin3f27_link.F1.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3x07_short.qeShort.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
From L3 Require Import lin3ex6u_base.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From L3 Require lin3xe1_wire lin3xg2_kind lin3xg2_pass lin3xg2_lean lin3xg2_four lin3xg2_lift lin3xg2_empty.

From L3 Require lin3xg2_level lin3xs4_line lin3xt0_lpass lin3xt0_lempty lin3xt0_lkind.
From L3 Require Import lin3xg2_level.
(* INTERFACE, table side: lin3xg2_level.tableSound with rowsLinked in place of rowsFact *)
Definition tableLinked (tab:nat->LineLevel->bool) : Prop := forall N r m CR QE,
 9<=level N<=level N -> Z.of_nat m=lM r -> liftsAt (level N) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q) -> (Z.of_nat (level N)<=1072000000)%Z ->
 CR<S QE -> Z.of_nat CR=startZ r -> Z.of_nat QE=endZ r -> tab N r=true -> lin3xt0_lkind.rowsLinked N m CR QE.
Section Checker.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableLinked tab.
Hypothesis Root : rootSound root.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : baseG tab root N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation startN := (startAt r m).
Local Notation endN := (lin3xg2_level.endN z r).
Let Cl := lin3xg2_level.class_ok tab root z r T.
Let K : 9<=ka<=ka := proj1 (proj2 (proj1 Cl)).
Let V : Z.of_nat m=lM r := proj2 (proj2 (proj2 (proj2 (proj1 Cl)))).
Theorem core_links (src dst0:Q*tape) fr0 qe : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (S (S (S z))) z dst0 -> lS r<>CrossFour -> lS r<>MergeLift -> lR r<>Lean ->
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Start Run En Nf Nl Nr Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3xg2_level.last_z tab root z r T) as last_z. pose proof (lin3xg2_level.end_z tab root z r T) as end_z. pose proof (lin3xg2_level.start_z tab root z r T) as start_z.
 assert (E1:endN=QL) by (unfold lin3xg2_level.endN;destruct (lS r);try reflexivity;contradiction). assert (E2:endZ r=lQ r) by (rewrite <-end_z,E1;exact last_z).
 assert (E3:slotE (lS r)=0%Z) by (destruct (lS r);try reflexivity;contradiction).
 pose proof (lin3xg2_level.size_t tab root z r T) as Si. rewrite E2,E3 in Si. pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (startZ r) last_z start_z Si) as Sf.
 pose proof (lin3xg2_level.limits tab root Root z r T) as Lim. pose proof (lin3xg2_level.rooms tab root z r T) as Rooms. pose proof (lin3xg2_level.cap_t tab root z r T) as Cap.
 pose proof (lin3xg2_level.late tab root z r T) as Late. pose proof (lin3xg2_level.room_c tab root z r T) as room_c.
 destruct (Tab N r m startN endN K V (proj2 Cl) Lim Rooms Cap Late start_z end_z (proj2 (proj2 (proj2 (proj2 (lin3xg2_level.parts5 tab root z r T))))))
  as (lc & lt & qs & hc & P & g & ws & all & fs & Orb & Sh & Len & Gr & Fr & La).
 pose proof (lin3xg2_level.zero_t tab root z r T) as Zero. rewrite E1 in Zero,Gr. destruct (lR r) eqn:ER;[|contradiction Nr;reflexivity|].
 - destruct (lin3xg2_level.ordinary_t tab root Root z r T ER) as (T0 & RD). assert (Es:startN=C) by (unfold startAt;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
   exact (lin3xt0_lpass.line_from_links lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 (lin3xg2_level.class_low z) (proj1 (proj1 Cl)) (lin3xg2_level.low3 tab root z r T) (lin3xg2_level.mod_low tab root z r T) K
    (proj2 Cl) (lin3xg2_level.low1 tab root z r T) (lin3xg2_level.low2 tab root z r T) T0 RD room_c Pa Near Zero Sf Orb Sh Len (Fr (lin3x32_line.slotFront (lT r))) (La _) Gr Start Run Out Hand).
 - destruct (lin3xg2_level.empty_t tab root Root z r T ER) as (T0 & RD). assert (Es:startN=S C) by (unfold startAt;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
   exact (lin3xt0_lempty.line_from_links_empty lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 (lin3xg2_level.class_low z) (proj1 (proj1 Cl)) (lin3xg2_level.low3 tab root z r T) (lin3xg2_level.mod_low tab root z r T) K
    (proj2 Cl) (lin3xg2_level.low1 tab root z r T) (lin3xg2_level.low2c tab root z r T) T0 RD room_c Pa Near Zero Sf Orb Sh Len (Fr (emptyFront (lT r))) (La _) Gr Start Run Out Hand).
Qed.
End Level.
Definition notLean (r:LineLevel) : bool := match lR r with Lean => false | _ => true end.
Theorem rest_links N r : baseG tab root N (lin3xe1_wire.asPass r)=true -> notLean r=true -> lin3xs4_line.LineRest N /\ lin3xs4_line.factsOf N r.
Proof.
 intros T Nr. split;[|exact (lin3xg2_level.facts_n tab root N _ T)]. intros src dst0 Start Run En (fr & qe & Pa & Near).
 destruct (lin3xg2_level.big N (lin3xg2_level.five tab root N _ T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 refine (core_links z _ T src dst0 fr qe Start Run En ltac:(discriminate) ltac:(discriminate) _ Pa Near).
 cbn [lin3xe1_wire.asPass lR]. intro E. unfold notLean in Nr. rewrite E in Nr. discriminate Nr.
Qed.
End Checker.
