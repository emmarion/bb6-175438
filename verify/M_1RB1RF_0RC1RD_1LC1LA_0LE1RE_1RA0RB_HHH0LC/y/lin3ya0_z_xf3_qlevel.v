(* lin3ya0_z_xf3_qlevel: lin3xf3_qlevel, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3x40_rootg lin3xs6_z_x40_rootg lin3x08_plug lin3xs6_z_x08_plug lin3x08_ready lin3xs6_z_x08_ready lin3exe_ostep lin3xs6_z_exe_ostep lin3ya0_z_exe_ostep lin3ex6u_c_w09_stepr lin3ya0_z_ex6u_c_w09_stepr.
From L3 Require lin3i43_rows lin3xs6_z_i43_rows lin3h36_four lin3x12_line lin3xf3_level lin3ya0_z_xf3_level lin3xf3_ofree lin3xs6_z_xf3_ofree lin3xf3_olstep lin3ya0_z_xf3_olstep lin3xf3_num lin3ya0_z_xf3_num lin3xb1_again lin3w09_cut lin3w48_c_x40_num lin3ya0_z_w48_c_x40_num lin3e772_index lin3h70_root lin3h68_root lin3e669_align lin3e38_lvl lin3e672_lean lin3x28_full lin3xs6_z_x28_full lin3x38_three lin3xs6_z_x38_three lin3w48_c_y01h_three lin3ya0_z_w48_c_y01h_three lin3x14_guard lin3xs6_z_x14_guard.
From L3 Require lin3ex6_open lin3ex6_mid lin3ex6_tie lin3xs6_z_ex6_tie lin3x21_open.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e35_kap lin3e395_band lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_row lin3e573_order lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e83_law lin3e9_unit lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h15_e505_pay lin3h17_e546_gate lin3h22_values lin3h92_meter lin3h94_tail lin3i22_rear lin3i38_root lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w48_c_x12_line lin3ya0_z_w48_c_x12_line lin3w48_c_x21_safe lin3ya0_z_w48_c_x21_safe lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3w48_fast lin3ya0_z_w48_fast lin3ex6u_fast lin3ya0_z_ex6u_fast lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x03_tape lin3xs6_z_x03_tape lin3x07_cross lin3xs6_z_x07_cross lin3x07_lend lin3xs6_z_x07_lend lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x31_line lin3xs6_z_x31_line lin3x32_frame lin3xs6_z_x32_frame lin3x32_one lin3xs6_z_x32_one lin3x34_cap lin3xb7_cap lin3ya0_z_xb7_cap lin3xf3_free lin3xs6_z_xf3_free lin3xf3_guard lin3xs6_z_xf3_guard lin3xb7_lend lin3xs6_z_xb7_lend lin3xb7_link lin3xs6_z_xb7_link lin3xf3_lstep lin3xs6_z_xf3_lstep lin3ya0_z_xf3_lstep lin3xf3_mid lin3xf3_num lin3ya0_z_xf3_num lin3xf3_orbit lin3xf3_root lin3xf3_rows lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap.
From L3 Require Import lin3e570_row.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xf3_qlevel.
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
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Notation d2k n := (lin3e41_fin.d3K (level n) 80 80 0).
Section DefsQ.
Local Open Scope Z_scope.
Definition rootsO (N:nat) (r:LineLevel) : bool :=
 lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutZ r+1) (lQ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r) &&& lin3ya0_z_w48_c_x40_num.occT (level N) (2*lM r+6).
Definition tableO (N:nat) (r:LineLevel) : bool :=
 rowsT (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition tableOF (N:nat) (r:LineLevel) : bool :=
 lin3ya0_z_ex6u_fast.rowsF (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition headO (N:nat) (r:LineLevel) : bool :=
 Nat.eqb (lT r) 1 &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&& rootsO N r.
Definition baseO (N:nat) (r:LineLevel) : bool := headO N r &&& tableO N r.
Definition lowOne (N:nat) (r:LineLevel) : bool := passS (lS r) &&& stopT N r &&& baseO N r.
Definition lowOneF (N:nat) (r:LineLevel) : bool := passS (lS r) &&& stopT N r &&& (headO N r &&& tableOF N r).
Theorem one_eq N r : lowOneF N r=lowOne N r. Proof. unfold lowOneF,lowOne,baseO,tableOF,tableO. rewrite lin3ya0_z_ex6u_fast.rows_l. reflexivity. Qed.
End DefsQ.
Theorem line_from_one lowa lowb n0 z m wd hh rc cb lc lt qs hc P g ws all fs bb fr0 qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=4*m+14 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+13 ->
 lin3x08_plug.occupiedAt (S n) m -> lin3exe_ostep.lowContact (S n) m -> (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3xs6_z_x07_site.passF (S n) (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) fr0 qe -> qeShort (S n)<=qe<=qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_x31_line.sizesFull (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP (S k))) (F1,3) all fs -> List.last fs (F1,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR Ek Z1 Zc K4 K17 Lf HD Big Oc Lw Room Pa Near Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (E:lin3x03_mid.cutDate m 2=CR) by (unfold lin3x03_mid.cutDate,CR;clear;lia).
 assert (Es:CR=S (4*m+13)) by (unfold CR;clear;lia).
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 pose proof (lin3x08_plug.occupied_ready (S n) m K7 Oc) as Rd. rewrite E in Rd.
 pose proof (lin3x08_plug.root_occupied (S n) m K7 HD Oc Room) as Rp. rewrite E in Rp.
 pose proof (lin3xs6_z_x08_ready.stop_passR (S n) CR (lin3x03_mid.cutRow (S n) m 2) _ _ _ K7 Rd Pa) as St.
 assert (Nf:lin3x03_tape.settle fr0<>FV) by (destruct fr0;discriminate).
 destruct (lin3xs6_z_x31_line.root_window (S n) (S z) CR _ all K1 Sz Gr Near) as (Lo & Hi).
 pose proof (proj2 (lin3xs6_z_x40_rootg.line_slot (S n) m K7 (proj1 Oc) Lw)) as Sl.
 assert (Gd:lin3xs6_z_x31_line.rootGuardFull (S n) (S z) CR qe (lin3x03_mid.cutRow (S n) m 2) (lin3x03_tape.settle fr0)).
 { rewrite Es in *. exact (lin3xs6_z_x40_rootg.line_guard (S n) m K7 Rd (proj1 Oc) Lw Zero Big _ _ _ Nf Lo Hi). }
 refine (lin3ya0_z_ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m CR (lin3x03_mid.cutRow (S n) m 2) wd (S QL) _ _
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb Rp St _ Start Run Out).
 exact (lin3xs6_z_x31_line.line_rows_full (S n) (S z) CR _ _ all K1 Sz Gr Near _ _ fs (F1,3) bb Nf Sh Len Sl Free Last Gd).
Qed.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : baseO N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts5 : Nat.eqb (lT r) 1=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true /\ rootsO N r=true /\ tableO N r=true.
Proof. pose proof T as H. unfold baseO,headO in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma class_all : ((1<=z /\ 9<=ka<=ka /\ ka mod 4=1 /\ 1000+4*ka<=m /\ Z.of_nat m=lM r)%nat /\ liftsAt ka) /\ (Z.of_nat ka<=Z.of_nat ka)%Z.
Proof.
 pose proof (proj1 (proj2 parts5)) as H. unfold classT in H. repeat rewrite lazy_and in H. destruct H as ((((A & O) & B) & E) & F).
 apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F. pose proof (Z2Nat.id (lM r) ltac:(clear - F;lia)) as V.
 assert (K:9<=ka) by (unfold level;clear - A;lia).
 split;[|exact B]. split;[repeat split;[clear - A;lia|exact K|apply le_n|exact E|clear - V F;lia|exact V]|]. exact (lin3ex6_open.ready_of _ O).
Qed.
Definition class_ok := proj1 class_all.
Lemma cap_t : (Z.of_nat ka<=Z.of_nat ka)%Z. Proof. exact (proj2 class_all). Qed.
Lemma ka_z : ka=S (S z)+6. Proof. unfold level. clear. lia. Qed.
Let V : Z.of_nat m=lM r := proj2 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Let K : 9<=ka<=ka := proj1 (proj2 (proj1 class_ok)).
Let Lf := proj2 class_ok.
Lemma ka7 : 7<=ka. Proof. pose proof (proj1 K) as A. clear - A. lia. Qed.
Lemma cut_z : Z.of_nat C=cutZ r.
Proof. pose proof V as W. unfold lin3x03_mid.cutDate,cutZ. clear - W. lia. Qed.
Definition startN : nat := S C.
Definition endN : nat := QL.
Lemma start_z : Z.of_nat startN=(cutZ r+1)%Z.
Proof. pose proof cut_z as W. unfold startN. clear - W. lia. Qed.
Lemma turn_t : lin3ya0_z_w48_c_y01g_num.turnT ka (lQ r)=true.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsO in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ turn_t)). Qed.
Lemma end_z : Z.of_nat endN=lQ r.
Proof. pose proof last_z as W. exact W. Qed.
Lemma room_s : startN<QL /\ forall Q,Q<startN -> lin3h05_origin.roomAtO true N Q.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsO in H. repeat rewrite lazy_and in H. destruct H as (((_ & E) & _) & _).
 exact (lin3w48_c_y01g_num.room_ok N startN (cutZ r+1)%Z (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z E).
Qed.
Lemma cut_le : C<=startN. Proof. unfold startN. clear. lia. Qed.
Lemma room_c Q : Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). pose proof cut_le as A. clear - H A. lia. Qed.
Lemma zero_t : (lin3e573_order.valueAt (d0 N) (r0 N) endN 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsO in H. repeat rewrite lazy_and in H. destruct H as ((_ & F) & _).
 exact (lin3ya0_z_w48_c_y01g_num.zero_ok ka endN (lQ r) ka7 end_z F).
Qed.
Lemma root_t : lT r=1 /\ lin3ya0_z_w48_c_x40_num.occT (level N) (2*lM r+6)=true.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsO in H. repeat rewrite lazy_and in H. destruct H as (_ & O).
 split;[apply Nat.eqb_eq;exact (proj1 parts5)|exact O].
Qed.
Lemma occ_t : lin3x08_plug.occupiedAt N m /\ lin3exe_ostep.lowContact N m.
Proof.
 destruct root_t as (E3 & O). pose proof (proj1 room_s) as L. unfold startN,lin3x03_mid.cutDate in L. rewrite E3 in L.
 destruct (lin3ya0_z_w48_c_x40_num.occ_ok ka (2*m+6) (2*lM r+6)%Z ka7 ltac:(pose proof V as W;clear - W;lia) O) as (Li & Ov & Lw).
 replace (S (2*(2*m+6))) with (4*m+13) in Li,Ov,Lw by (clear;lia).
 split;[|exact Lw]. split;[exact Li|]. split;[exact Ov|]. split;[exact (lin3exe_ostep.occupied_class N m Lw)|clear - L;lia].
Qed.
Lemma start_e : startN=4*m+14. Proof. unfold startN,lin3x03_mid.cutDate. rewrite (proj1 root_t). clear. lia. Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply (proj1 (proj1 occ_t)). clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply room_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsT ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (cutZ r+1) (lQ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 parts5)))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : startN<S endN.
Proof. pose proof (proj1 room_s) as H. unfold endN. clear - H. lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table startN endN start_z end_z.
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Definition orbit_t := lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Definition shape_t := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite count_all. reflexivity. Qed.
Definition grow_t := grow_all N _ m h2x q2 c _ _ K ka_z Ch startN endN late Gz.
Definition rows_t f0 := rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti startN endN late Gz f0.
Lemma last_t f0 : List.last fs f0=(F1,3).
Proof. rewrite last_all. rewrite (front_ok N _ c _ _ _ D _ _ Qx table). reflexivity. Qed.
Lemma class_low : level (S (S (S z)))=z+7. Proof. unfold level. clear. lia. Qed.
Lemma mod_low : level (S (S (S z))) mod 4=0.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj1 class_ok)))) as H. change (level N) with (S (level (S (S (S z))))) in H. revert H. generalize (level (S (S (S z)))). clear. intros k H.
 pose proof (Nat.div_mod_eq (S k) 4) as E. rewrite H in E. replace k with (S k/4*4) by (clear - E;lia). apply Nat.Div0.mod_mul.
Qed.
Let M1 : 1000+4*ka<=m := proj1 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Lemma low1 : level N<=16*m+43. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low3 : (Z.of_nat z+17<=Z.of_nat z+17)%Z. Proof. pose proof cap_t as A. rewrite ka_z in A. clear - A. lia. Qed.
Lemma size_t : lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true. Proof. exact (proj1 (proj2 (proj2 parts5))). Qed.
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Theorem core_one fr0 qe :
 lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (cutZ r+1)%Z last_z start_z size_t) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. pose proof (proj2 room_s) as Ro. unfold endN in *. rewrite start_e in Sf,Gr,Ro.
 assert (Rm:forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true N Q) by (intros Q H;apply Ro;clear - H;lia).
 assert (Bg:2*(8*level N+64)<=4*m+13) by (pose proof (proj1 K) as A;pose proof (proj1 (proj2 (proj2 (proj2 (proj1 class_ok))))) as B;clear - A B;lia).
 exact (line_from_one lowa lowb (S (S z)) z m _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
   Lf low1 Bg (proj1 occ_t) (proj2 occ_t) Rm Pa Near Zero Sf orbit_t shape_t count_t (rows_t F1) (last_t _) Gr Start Run Out Hand).
Qed.
End Steps.
End Level.
Lemma fiveO N r : baseO N r=true -> 5<=N.
Proof. intro T. unfold baseO,headO,classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Theorem one_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> lowOne N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold lowOne in H. repeat rewrite lazy_and in H. destruct H as ((Ps & B) & T). destruct (big N (fiveO N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _). pose proof (ka7 z r T) as K7. pose proof (turn_t z r T) as Tu.
 unfold stopT in B. destruct (lS r) eqn:ES;try discriminate Ps.
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   refine (core_one z r T src dst0 Start Run En _ _ (lin3xs6_z_x32_one.pass_oneF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.one_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_one _ K9 K41:lin3xs6_z_x32_one.qeOne _=_). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   refine (core_one z r T src dst0 Start Run En _ _ (lin3xs6_z_x07_cross.pass_twoF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.two_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3ya0_z_w48_c_y01g_num.short_ok _ _ K9 Tu B) as (S1 & S2).
   refine (core_one z r T src dst0 Start Run En _ _ (lin3xs6_z_x07_short.pass_shortF _ K41 K9 Ga S1 S2) _). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   exact (core_one z r T src dst0 Start Run En _ _ (lin3xs6_z_x28_full.pass_fullF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.fullb_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   exact (core_one z r T src dst0 Start Run En _ _ (lin3xs6_z_x38_three.pass_threeF _ K41 K9 Ga (lin3ya0_z_w48_c_y01h_three.three_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
Qed.
End WidthS.
