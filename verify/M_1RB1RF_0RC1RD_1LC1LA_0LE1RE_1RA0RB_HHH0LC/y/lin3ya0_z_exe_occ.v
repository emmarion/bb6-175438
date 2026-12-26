(* lin3ya0_z_exe_occ: lin3exe_occ, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3ex6u_fast lin3ya0_z_ex6u_fast lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3exe_ostep lin3xs6_z_exe_ostep lin3ya0_z_exe_ostep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3w48_c_x40_num lin3ya0_z_w48_c_x40_num lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x08_plug lin3xs6_z_x08_plug lin3x21_open lin3x32_frame lin3xs6_z_x32_frame lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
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
Import ListNotations.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3exe_occ.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeTwo := lin3x03_ltwo.qeTwo.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation twoTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n))))).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition classO (N:nat) (r:OccLevel) : bool := Nat.leb 5 N &&& lin3x21_open.openTest (level N) &&& (Z.of_nat (level N)<=?Z.of_nat (level N))%Z &&& Nat.eqb (level N mod 4) 1 &&& (1000+4*Z.of_nat (level N)<=?oM r)%Z.
Definition rootO (N:nat) (r:OccLevel) : bool :=
 lin3ya0_z_w48_c_y01g_num.turnT (level N) (oQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutC r) (oQ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (oQ r) &&& lin3ya0_z_w48_c_x40_num.occT (level N) (2*oM r+6).
Definition tableO (N:nat) (r:OccLevel) : bool :=
 rowsT (level N) (N-2) (lastC r) (lin3w48_c_y01g_num.scaleZ (level N)) (oM r) (idx (oU r)) (quo (oU r)) (datesZ (N-2) (oCut r)) (cutC r) (oQ r).
Definition levelT (N:nat) (r:OccLevel) : bool :=
 lin3ya0_z_w48_c_y01g_num.fourT (level N) (oQ r) &&& classO N r &&& lin3w48_c_y01g_num.sizeT 1 N (N-3) (oQ r) (oQ r) (cutC r) &&& rootO N r &&& tableO N r.
Section Level.
Variables (z:nat) (r:OccLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : levelT N r=true.
Local Notation m := (Z.to_nat (oM r)).
Local Notation C := (4*m+14).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (oCut r)).
Local Notation h2x := (Z.to_nat (idx (oU r))).
Local Notation q2 := (Z.to_nat (quo (oU r))).
Local Notation c := (lastC r).
Lemma parts : lin3ya0_z_w48_c_y01g_num.fourT ka (oQ r)=true /\ classO N r=true /\ lin3w48_c_y01g_num.sizeT 1 N (S z) (oQ r) (oQ r) (cutC r)=true /\ rootO N r=true /\ tableO N r=true.
Proof. pose proof T as H. unfold levelT in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma class_x : ((1<=z /\ 9<=ka<=ka /\ ka mod 4=1 /\ 1000+4*ka<=m /\ Z.of_nat m=oM r)%nat /\ lin3ex6_open.openReady ka) /\ (Z.of_nat ka<=Z.of_nat ka)%Z.
Proof.
 pose proof (proj1 (proj2 parts)) as H. unfold classO in H. repeat rewrite lazy_and in H. destruct H as ((((A & O) & B) & E) & F).
 apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F. pose proof (Z2Nat.id (oM r) ltac:(clear - F;lia)) as V.
 assert (K:9<=ka) by (unfold level;clear - A;lia).
 split;[|exact B]. split;[repeat split;[clear - A;lia|exact K|apply le_n|exact E|clear - V F;lia|exact V]|exact (lin3ex6_open.ready_of _ O)].
Qed.
Definition class_o := proj1 (proj1 class_x).
Lemma cap_o : (Z.of_nat ka<=Z.of_nat ka)%Z. Proof. exact (proj2 class_x). Qed.
Let V : Z.of_nat m=oM r := proj2 (proj2 (proj2 (proj2 class_o))).
Let K : 9<=ka<=ka := proj1 (proj2 class_o).
Let Lf : lin3ex6_open.openReady ka := proj2 (proj1 class_x).
Let M1 : 1000+4*ka<=m := proj1 (proj2 (proj2 (proj2 class_o))).
Lemma ka7o : 7<=ka. Proof. pose proof (proj1 K) as A. clear - A. lia. Qed.
Lemma ka_o : ka=S (S z)+6. Proof. unfold level. clear. lia. Qed.
Lemma cut_o : Z.of_nat C=cutC r. Proof. pose proof V as W. unfold cutC. clear - W. lia. Qed.
Lemma root_o : lin3ya0_z_w48_c_y01g_num.turnT ka (oQ r)=true /\ lin3w48_c_y01g_num.roomT ka (cutC r) (oQ r)=true /\ lin3ya0_z_w48_c_y01g_num.zeroT0 ka (oQ r)=true /\ lin3ya0_z_w48_c_x40_num.occT ka (2*oM r+6)=true.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts)))) as H. unfold rootO in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma last_o : Z.of_nat QL=oQ r. Proof. exact (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ (proj1 root_o))). Qed.
Lemma room_o : C<QL /\ forall Q,Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. exact (lin3w48_c_y01g_num.room_ok N C (cutC r) (oQ r) (proj1 K) (proj1 (proj2 (proj2 class_o))) cut_o last_o (proj1 (proj2 root_o))). Qed.
Lemma zero_o : (lin3e573_order.valueAt (d0 N) (r0 N) QL 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof. exact (lin3ya0_z_w48_c_y01g_num.zero_ok ka QL (oQ r) ka7o last_o (proj1 (proj2 (proj2 root_o)))). Qed.
Theorem occupied_o : lin3x08_plug.occupiedAt N m /\ lin3exe_ostep.lowContact N m.
Proof.
 destruct (lin3ya0_z_w48_c_x40_num.occ_ok ka (2*m+6) (2*oM r+6)%Z ka7o ltac:(pose proof V as W;clear - W;lia) (proj2 (proj2 (proj2 root_o)))) as (Li & Ov & Lw).
 replace (S (2*(2*m+6))) with (4*m+13) in Li,Ov,Lw by (clear;lia).
 split;[|exact Lw]. split;[exact Li|]. split;[exact Ov|]. split;[exact (lin3exe_ostep.occupied_class N m Lw)|exact (proj1 room_o)].
Qed.
Lemma limits_o Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply (proj1 (proj1 occupied_o)). clear - H. lia. Qed.
Lemma rooms_o Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_o). clear - H. lia. Qed.
Lemma table_o : rowsT ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (oM r) (idx (oU r)) (quo (oU r)) D (cutC r) (oQ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 parts)))). Qed.
Let Qx := quo_range (oU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table_o.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7o V Qx table_o.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table_o.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table_o.
Lemma late_o : C<S QL. Proof. pose proof (proj1 room_o) as H. clear - H. lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table_o C QL cut_o last_o.
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Definition orbit_o := lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K ka_o Lf limits_o rooms_o Ch Nm Sz Ti.
Definition shape_o := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_o : length all=3+S z. Proof. rewrite count_all. reflexivity. Qed.
Definition grow_o := grow_all N _ m h2x q2 c _ _ K ka_o Ch C QL late_o Gz.
Definition rows_o f0 := rows_all N _ m h2x q2 c _ _ K ka_o Lf limits_o Ch Nm Sz Ti C QL late_o Gz f0.
Lemma last_f f0 : List.last fs f0=(F1,3).
Proof. rewrite last_all. rewrite (front_ok N _ c _ _ _ D _ _ Qx table_o). reflexivity. Qed.
Lemma low1o : level N<=16*m+43. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low2o : 2*(8*level N+64)<=4*m+13. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low3o : (Z.of_nat z+17<=Z.of_nat z+17)%Z. Proof. pose proof cap_o as A. rewrite ka_o in A. clear - A. lia. Qed.
Lemma class_l : level (S (S (S z)))=z+7. Proof. unfold level. clear. lia. Qed.
Lemma mod_l : level (S (S (S z))) mod 4=0.
Proof.
 pose proof (proj1 (proj2 (proj2 class_o))) as H. change (level N) with (S (level (S (S (S z))))) in H. revert H. generalize (level (S (S (S z)))). clear. intros k H.
 pose proof (Nat.div_mod_eq (S k) 4) as E. rewrite H in E. replace k with (S k/4*4) by (clear - E;lia). apply Nat.Div0.mod_mul.
Qed.
Lemma room_b Q : Q<4*m+13 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_o). clear - H. lia. Qed.
Theorem core src dst0 : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (S (S (S z))) z dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Start Run (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3w48_c_y01g_num.fours_ok N (S z) C (oQ r) (cutC r) last_o cut_o (proj1 (proj2 (proj2 parts)))) as Sf.
 pose proof (lin3ya0_z_w48_c_y01g_num.four_ok N (oQ r) ka7o (proj1 root_o) (proj1 parts)) as Fo.
 exact (lin3ya0_z_exe_ostep.line_from_four_occupied lowa lowb (S (S z)) z m _ hh rc cb _ _ _ _ _ _ _ all fs 3 src dst0 class_l (proj1 class_o) low3o mod_l K
  Lf low1o low2o (proj1 occupied_o) (proj2 occupied_o) room_b
  Fo zero_o Sf orbit_o shape_o count_o (rows_o F1) (last_f _) grow_o Start Run Out Hand).
Qed.
End Level.
Theorem occupied_level N r src dst0 : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> levelT N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En T. assert (L:5<=N) by (pose proof T as H;unfold levelT,classO in H;repeat rewrite lazy_and in H;apply Nat.leb_le;tauto).
 assert (X:exists z,N=S (S (S (S z)))) by (exists (N-4);clear - L;lia). destruct X as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (core z r T src dst0 Start Run En).
Qed.
Definition levelF (N:nat) (r:OccLevel) : bool :=
 lin3ya0_z_w48_c_y01g_num.fourT (level N) (oQ r) &&& classO N r &&& lin3w48_c_y01g_num.sizeT 1 N (N-3) (oQ r) (oQ r) (cutC r) &&& rootO N r &&&
 lin3ya0_z_ex6u_fast.rowsF (level N) (N-2) (lastC r) (lin3w48_c_y01g_num.scaleZ (level N)) (oM r) (idx (oU r)) (quo (oU r)) (datesZ (N-2) (oCut r)) (cutC r) (oQ r).
Theorem occ_eq N r : levelF N r=levelT N r.
Proof. unfold levelF,levelT,tableO. rewrite lin3ya0_z_ex6u_fast.rows_l. reflexivity. Qed.
End WidthS.
