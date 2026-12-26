(* lin3ya8_z_xt0_lrest: lin3xt0_lrest over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e594_prefix lin3e659_bound lin3e669_align lin3e671_law lin3e678_scale lin3e696_room lin3e699_guard lin3e712_rest lin3e716_iter lin3e716_seed lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e257_measured lin3e395_band lin3ex6_open lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3i22_rear lin3v05_end lin3w48_c_y01g_num lin3x03_mid lin3x07_short lin3xs6_z_x07_site lin3x31_line lin3x32_frame lin3x32_line.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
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
From L3 Require Import lin3e223_place.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xe1_wire.
From L3 Require lin3xg2_level lin3ya0_z_xg2_level lin3ya3_z_xs4_line lin3ya8_z_xt0_lpass lin3ya8_z_xt0_lempty lin3ya8_z_xt0_lkind.
From L3 Require Import lin3xg2_level lin3xs6_z_xg2_level lin3ya0_z_xg2_level.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt0_lrest.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Opaque lin3e671_law.rootDate.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Opaque upperP.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3x07_short.qeShort.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition tableLinked (tab:nat->LineLevel->bool) : Prop := forall N r m CR QE,
 9<=level N<=level N -> Z.of_nat m=lM r -> liftsAt (level N) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q) -> (Z.of_nat (level N)<=Z.of_nat (level N))%Z ->
 CR<S QE -> Z.of_nat CR=startZ r -> Z.of_nat QE=endZ r -> tab N r=true -> lin3ya8_z_xt0_lkind.rowsLinked N m CR QE.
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
Local Notation endN := (lin3ya0_z_xg2_level.endN z r).
Let Cl := lin3ya0_z_xg2_level.class_ok tab root z r T.
Let K : 9<=ka<=ka := proj1 (proj2 (proj1 Cl)).
Let V : Z.of_nat m=lM r := proj2 (proj2 (proj2 (proj2 (proj1 Cl)))).
Theorem core_links (src dst0:Q*tape) fr0 qe : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (S (S (S z))) z dst0 -> lS r<>CrossFour -> lS r<>MergeLift -> lR r<>Lean ->
 lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Start Run En Nf Nl Nr Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3ya0_z_xg2_level.last_z tab root z r T) as last_z. pose proof (lin3ya0_z_xg2_level.end_z tab root z r T) as end_z. pose proof (lin3ya0_z_xg2_level.start_z tab root z r T) as start_z.
 assert (E1:endN=QL) by (unfold lin3ya0_z_xg2_level.endN;destruct (lS r);try reflexivity;contradiction). assert (E2:endZ r=lQ r) by (rewrite <-end_z,E1;exact last_z).
 assert (E3:slotE (lS r)=0%Z) by (destruct (lS r);try reflexivity;contradiction).
 pose proof (lin3ya0_z_xg2_level.size_t tab root z r T) as Si. rewrite E2,E3 in Si. pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (startZ r) last_z start_z Si) as Sf.
 pose proof (lin3ya0_z_xg2_level.limits tab root Root z r T) as Lim. pose proof (lin3ya0_z_xg2_level.rooms tab root z r T) as Rooms. pose proof (lin3ya0_z_xg2_level.cap_t tab root z r T) as Cap.
 pose proof (lin3ya0_z_xg2_level.late tab root z r T) as Late. pose proof (lin3ya0_z_xg2_level.room_c tab root z r T) as room_c.
 destruct (Tab N r m startN endN K V (proj2 Cl) Lim Rooms Cap Late start_z end_z (proj2 (proj2 (proj2 (proj2 (lin3ya0_z_xg2_level.parts5 tab root z r T))))))
  as (lc & lt & qs & hc & P & g & ws & all & fs & Orb & Sh & Len & Gr & Fr & La).
 pose proof (lin3ya0_z_xg2_level.zero_t tab root z r T) as Zero. rewrite E1 in Zero,Gr. destruct (lR r) eqn:ER;[|contradiction Nr;reflexivity|].
 - destruct (lin3ya0_z_xg2_level.ordinary_t tab root Root z r T ER) as (T0 & RD). assert (Es:startN=C) by (unfold startAt;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
   exact (lin3ya8_z_xt0_lpass.line_from_links lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 (lin3xg2_level.class_low z) (proj1 (proj1 Cl)) (lin3ya0_z_xg2_level.low3 tab root z r T) (lin3ya0_z_xg2_level.mod_low tab root z r T) K
    (proj2 Cl) (lin3ya0_z_xg2_level.low1 tab root z r T) (lin3ya0_z_xg2_level.low2 tab root z r T) T0 RD room_c Pa Near Zero Sf Orb Sh Len (Fr (lin3x32_line.slotFront (lT r))) (La _) Gr Start Run Out Hand).
 - destruct (lin3ya0_z_xg2_level.empty_t tab root Root z r T ER) as (T0 & RD). assert (Es:startN=S C) by (unfold startAt;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
   exact (lin3ya8_z_xt0_lempty.line_from_links_empty lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 (lin3xg2_level.class_low z) (proj1 (proj1 Cl)) (lin3ya0_z_xg2_level.low3 tab root z r T) (lin3ya0_z_xg2_level.mod_low tab root z r T) K
    (proj2 Cl) (lin3ya0_z_xg2_level.low1 tab root z r T) (lin3ya0_z_xg2_level.low2c tab root z r T) T0 RD room_c Pa Near Zero Sf Orb Sh Len (Fr (emptyFront (lT r))) (La _) Gr Start Run Out Hand).
Qed.
End Level.
Theorem rest_links N r : baseG tab root N (lin3xe1_wire.asPass r)=true -> notLean r=true -> lin3ya3_z_xs4_line.LineRest N /\ lin3ya3_z_xs4_line.factsOf N r.
Proof.
 intros T Nr. split;[|exact (lin3ya0_z_xg2_level.facts_n tab root N _ T)]. intros src dst0 Start Run En (fr & qe & Pa & Near).
 destruct (lin3xg2_level.big N (lin3ya0_z_xg2_level.five tab root N _ T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 refine (core_links z _ T src dst0 fr qe Start Run En ltac:(discriminate) ltac:(discriminate) _ Pa Near).
 cbn [lin3xe1_wire.asPass lR]. intro E. unfold notLean in Nr. rewrite E in Nr. discriminate Nr.
Qed.
End Checker.
End WidthS.
