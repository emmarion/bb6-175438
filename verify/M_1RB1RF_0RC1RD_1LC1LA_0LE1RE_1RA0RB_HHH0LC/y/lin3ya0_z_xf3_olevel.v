(* lin3ya0_z_xf3_olevel: lin3xf3_olevel, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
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
From L3 Require Import lin3xf3_olevel.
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
Theorem lowRoot_ok n (m:nat) A : (7<=level n)%nat -> Z.of_nat (2*m+7)=A -> lin3ya0_z_w48_c_x40_num.occT (level n) A=true -> (S (lin3x03_mid.cutDate m 3)<lastTurnL (level n))%nat ->
 lin3xf3_root.thirdRootAt n m /\
 (0<=@lin3h15_e505_pay.exitPay true (level n) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true (level n) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))<=11*4^Z.of_nat (upperP (level n)))%Z.
Proof.
 intros K EA T Late. destruct (lin3ya0_z_w48_c_x40_num.occ_ok (level n) (2*m+7) A K EA T) as (Lim & Over & Low).
 assert (EC:S (2*(2*m+7))=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;clear;lia). rewrite EC in Lim,Over,Low.
 pose proof (lin3xf3_root.third_price n m K) as Px. rewrite (lin3xf3_num.Dt m) in Px.
 destruct (lin3xf3_root.third_mark m) as [Mk _]. rewrite (lin3xf3_num.Dt m) in Mk. rewrite Mk,Px in Low.
 set (x:=@lin3h15_e505_pay.exitPay true (level n) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))) in *.
 assert (X0:(0<=x)%Z).
 { rewrite <-Px. destruct (lin3h70_root.bottom_readyL true (level n) K) as (Vi & _).
   refine (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Vi))))) (lin3e669_align.floor_value _ _ (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) Vi _)). unfold lin3x03_mid.cutDate. clear. lia. }
 assert (F:lin3h68_root.firstOverL true (level n) (lin3x03_mid.cutDate m 3)) by exact (conj Lim Over).
 pose proof (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia)) as Rg.
 pose proof (Z.pow_le_mono_r 4 4 (Z.of_nat (upperP (level n))) eq_refl ltac:(change (lin3e38_lvl.PL (level n) 1) with (upperP (level n)) in Rg;pose proof (proj1 Rg);clear - H;lia)) as B4. change (4^4)%Z with 256%Z in B4.
 destruct (low_wide (upperP (level n)) (4^Z.of_nat (upperP (level n)))%Z x Low ltac:(revert B4;generalize (4^Z.of_nat (upperP (level n)))%Z;clear;intros;nia) X0 ltac:(clear - B4;lia)) as (W1 & W2).
 split;[|exact (conj X0 W1)].
 split;[exact Lim|]. split;[exact Over|]. split.
 - apply lin3xf3_root.high_price;[exact K|exact F|rewrite <-EC;rewrite <-Nat.add_1_l,Nat.mul_comm,Nat.Div0.mod_add;reflexivity|]. rewrite Mk,Px. left. exact Low.
 - split;[exact W2|exact Late].
Qed.
Section DefsO.
Local Open Scope Z_scope.
Definition rootsO (N:nat) (r:LineLevel) : bool :=
 lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutZ r+1) (lQ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r) &&& lin3ya0_z_w48_c_x40_num.occT (level N) (2*lM r+7).
Definition extraO (N:nat) (r:LineLevel) : bool :=
 growO (N-2) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r) &&& lin3ya0_z_w48_c_y01g_fast.zeroLZ (level N) 0 (lM r+1) (lin3w48_c_y01g_num.scaleZ (level N)).
Definition tableO (N:nat) (r:LineLevel) : bool :=
 rowsT (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition tableOF (N:nat) (r:LineLevel) : bool :=
 lin3ya0_z_ex6u_fast.rowsF (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition headO (N:nat) (r:LineLevel) : bool :=
 Nat.eqb (lT r) 3 &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&& rootsO N r &&& extraO N r.
Definition baseO (N:nat) (r:LineLevel) : bool := headO N r &&& tableO N r.
Definition lowLine (N:nat) (r:LineLevel) : bool := passS (lS r) &&& stopT N r &&& baseO N r.
Definition lowLineF (N:nat) (r:LineLevel) : bool := passS (lS r) &&& stopT N r &&& (headO N r &&& tableOF N r).
Theorem low_eq N r : lowLineF N r=lowLine N r. Proof. unfold lowLineF,lowLine,baseO,tableOF,tableO. rewrite lin3ya0_z_ex6u_fast.rows_l. reflexivity. Qed.
End DefsO.
Theorem line_from_low lowa lowb n0 z m wd hh rc cb lc lt qs hc P g ws all bb fr0 qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let C:=lin3x03_mid.cutDate m 3 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=C ->
 lin3xf3_root.thirdRootAt (S n) m ->
 (0<=@lin3h15_e505_pay.exitPay true (S k) C (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true (S k) C (S (S (2*m+4+2)))<=11*4^Z.of_nat (upperP (S k)))%Z ->
 (forall Q,Q<C -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3xs6_z_x07_site.passF (S n) (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) fr0 qe -> qeShort (S n)<=qe<=qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_x31_line.sizesFull (S n) (S z) (S C) ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws ->
 lin3xf3_root.visitedOnce (Pnx (upperP (S k))) (lin3e570_row.rowIn (lin3e41_fin.d3K (S k) 0 0 0) (@lin3h22_values.amountAt true (S k) 0) (S m)) (lin3i38_root.bump ws) ->
 (forall wz,lin3v20_mid.midRows lt qs (lin3i38_root.bump ws) wz -> wz=all) -> length all=3+S z ->
 (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upperP (S k)))+39)<=lo -> hi+rowsGrow all+4<=lin3e714_train.limit (Pnx (upperP (S k))) ->
   lin3xs6_z_xb7_link.linkOK 10 (Pnx (upperP (S k))) (lin3f27_link.FE,3) (F1,bb) lo hi all) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) (S C) (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL C Ek Z1 Zc K4 K17 Lf HD Big Th Wide Room Pa Near Zero Sz Orb Ag Sh Len Lk Gr Start Run Out Hand.
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 pose proof Th as (Lim & Over & Price & _ & Late). change (S C<QL) in Late.
 pose proof Price as (Odd & _ & Cap).
 pose proof (lin3x08_ready.ready_after (S n) C K7 (conj Lim Over) Odd Late) as Rd.
 pose proof (lin3xf3_root.third_refusal (S n) m (lin3i38_root.bump ws) K7 HD Th Room Ag) as Rp.
 pose proof (lin3xs6_z_x08_ready.stop_passR (S n) (S C) (lin3xf3_root.thirdRow (S n) m) _ _ _ K7 Rd Pa) as St.
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3i42_link.botOKG (dP (d0 (S n))) (FE,3) (lin3xf3_root.thirdRow (S n) m) /\ lin3xs6_z_x07_lend.frontV (lin3xf3_root.thirdRow (S n) m)=(FE,3)).
 { apply (lin3xf3_guard.third_slot (S n) m K7);rewrite EC;[exact Lim|exact Wide]. }
 assert (Nf:lin3x03_tape.settle fr0<>FV) by (destruct fr0;discriminate).
 refine (lin3ya0_z_xf3_olstep.pair_step_lowRO lowa lowb n0 z hh rc cb m (S C) (lin3xf3_root.thirdRow (S n) m) wd (S QL) _ _
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb Rp St _ Start Run Out).
 refine (lin3ya0_z_xf3_level.line_rows_link (S n) (S z) (S C) _ _ all _ _ bb K1 Sz Gr Near Nf Sh Len _ _).
 - rewrite (proj2 Sl). exact Lk.
 - destruct (lin3xs6_z_x31_line.root_window (S n) (S z) (S C) _ all K1 Sz Gr Near) as (Lo & Hi).
   exact (lin3xs6_z_xf3_guard.third_guard (S n) C QL _ K7 Rd Odd Cap (Nat.lt_le_incl _ _ Late) Zero Big (proj1 Sl) _ _ _ Nf Lo Hi).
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
Lemma parts5 : Nat.eqb (lT r) 3=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true /\ rootsO N r=true /\ (tableO N r=true /\ extraO N r=true).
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
Lemma root_t : lT r=3 /\ lin3ya0_z_w48_c_x40_num.occT (level N) (2*lM r+7)=true.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsO in H. repeat rewrite lazy_and in H. destruct H as (_ & O).
 split;[apply Nat.eqb_eq;exact (proj1 parts5)|exact O].
Qed.
Lemma third_t : lin3xf3_root.thirdRootAt N m /\
 (0<=@lin3h15_e505_pay.exitPay true ka (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true ka (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))<=11*4^Z.of_nat (upperP ka))%Z.
Proof.
 destruct root_t as (E3 & O). pose proof (proj1 room_s) as L. unfold startN in L. rewrite E3 in L.
 exact (lowRoot_ok N m (2*lM r+7)%Z ka7 ltac:(pose proof V as W;clear - W;lia) O L).
Qed.
Lemma limit_c Q : Q<C -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. rewrite (proj1 root_t) in H. exact (proj1 (proj1 third_t) Q H). Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply limit_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply room_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsT ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (cutZ r+1) (lQ r)=true.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 parts5))))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : startN<S endN.
Proof. pose proof (proj1 room_s) as H. unfold endN. clear - H. lia. Qed.
Lemma un_t : (lin3e573_order.valueAt (lin3e41_fin.d3K ka 80 80 0) (@lin3h22_values.amountAt true ka 0) (S m) 0<=lin3e9_unit.AP (dP (lin3e41_fin.d3K ka 80 80 0)))%Z.
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts5))))) as H. unfold extraO in H. apply lazy_and in H. destruct H as (_ & H). rewrite lin3ya0_z_w48_c_y01g_fast.zero_eq in H.
 pose proof (lin3ya0_z_w48_c_x12_line.zero_testL ka 0 (S m) (lM r+1)%Z _ ka7 (lin3w48_c_y01g_num.scale_ok ka) ltac:(pose proof V as W;clear - W;lia) H) as Un. pose proof (lin3ex6u_y01h_rows.rect_twod N _ m h2x q2 c _ _ K limits Ch Nm) as (Dd & _). destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 pose proof (lin3ex6u_y01h_rows.base_two N m K limits) as B. rewrite lin3e41_fin.lam3_T,(lin3e41_fin.kap3K_T ka) in B.
 exact (lin3x12_line.zero_line ka 0 _ _ _ (lin3h68_price.basePriceL true ka) ka7 Dd El Ek Ep B (lin3x12_line.line_two ka ka7) Un).
Qed.
Lemma grow_z : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) (S (S z)) (Z.of_nat startN) (Z.of_nat endN) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt (HfOf D) (qfOf D) j)) (fun j=>Z.of_nat (Mf h2x (HfOf D) j)).
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts5))))) as H. unfold extraO in H. apply lazy_and in H. destruct H as (H & _). unfold growO in H. apply Z.leb_le in H.
 unfold lin3xf3_ofree.growthO. change (Z.of_nat (P0K ka)) with (lin3e83_law.pK ka). rewrite (lin3w48_c_y01g_num.scale_ok ka),start_z,end_z,V,(dt2_z N _ c _ _ _ D _ _ Qx table).
 rewrite (grow_ext (lin3w48_c_y01g_num.scaleZ ka) _ _ (tz D) (mz (idx (lU r)) D) (S (S (S z))) 0);[exact H|].
 intros j J. split;[apply (dt_z N _ c _ _ _ D _ _ Qx table)|apply (mf_z N _ c _ _ _ D _ _ Qx table)];clear - J;lia.
Qed.
Local Notation all := (lin3xs6_z_xf3_ofree.allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Definition orbit_t := lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Lemma again_t : lin3xf3_root.visitedOnce (Pnx (upperP ka)) (lin3e570_row.rowIn (lin3e41_fin.d3K ka 0 0 0) (@lin3h22_values.amountAt true ka 0) (S m)) (lin3i38_root.bump (lin3ex6u_y01h_orbit.wsAll N m h2x q2 c (HfOf D) (qfOf D))).
Proof.
 pose proof (lin3ex6u_y01h_orbit.cuts_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz) as Cu.
 destruct (cuts_again _ _ _ _ _ _ _ _ _ Cu) as (u & fv & ws' & Ew & _ & Ag). rewrite Ew. intro X. specialize (Ag (S m) X (le_S _ _ (le_n _))).
 assert (E1:forall v,lin3e570_row.rowIn (lin3e41_fin.d3K ka 0 0 0) (@lin3h22_values.amountAt true ka 0) v=lin3e570_row.rowIn (lin3e41_fin.d3K ka 80 80 0) (@lin3h22_values.amountAt true ka 0) v) by (intro v;unfold lin3e570_row.rowIn;cbn [lin3e41_fin.d3K dlam dkap];reflexivity).
 rewrite E1. exact Ag.
Qed.
Definition shape_t := lin3xf3_ofree.shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite lin3xf3_ofree.count_all. reflexivity. Qed.
Definition grow_t := lin3xs6_z_xf3_ofree.grow_all N _ m h2x q2 c _ _ K ka_z Ch startN endN late grow_z.
Definition rows_t f0 := lin3xs6_z_xf3_ofree.rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti un_t startN endN late grow_z f0.
Lemma last_t f0 : List.last (lin3xs6_z_xf3_ofree.allFronts (S (S z)) q2 c (qfOf D)) f0=(F1,3).
Proof. rewrite lin3xf3_ofree.last_all. rewrite (front_ok N _ c _ _ _ D _ _ Qx table). reflexivity. Qed.
Lemma link_t lo hi : Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upperP ka))+39)<=lo -> hi+rowsGrow all+4<=lin3e714_train.limit (Pnx (upperP ka)) ->
 lin3xs6_z_xb7_link.linkOK 10 (Pnx (upperP ka)) (lin3f27_link.FE,3) (F1,3) lo hi all.
Proof.
 intros Lo Hi. destruct (lin3xs6_z_x14_guard.rows_all_two all _ 10 (Pnx (upperP ka)) (lin3f27_link.FE,3) lo hi (rows_t lin3f27_link.FE) Lo Hi) as (Ro & Rf).
 rewrite <-(last_t (lin3f27_link.FE,3)),<-Rf. exact (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ Ro).
Qed.
Lemma class_low : level (S (S (S z)))=z+7. Proof. unfold level. clear. lia. Qed.
Lemma mod_low : level (S (S (S z))) mod 4=0.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj1 class_ok)))) as H. change (level N) with (S (level (S (S (S z))))) in H. revert H. generalize (level (S (S (S z)))). clear. intros k H.
 pose proof (Nat.div_mod_eq (S k) 4) as E. rewrite H in E. replace k with (S k/4*4) by (clear - E;lia). apply Nat.Div0.mod_mul.
Qed.
Let M1 : 1000+4*ka<=m := proj1 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Lemma low1 : level N<=16*m+43. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low2 : 2*(8*level N+64)<=4*m+11. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low2c : 2*(8*level N+64)<=C. Proof. pose proof low2 as B. unfold lin3x03_mid.cutDate. clear - B. lia. Qed.
Lemma low3 : (Z.of_nat z+17<=Z.of_nat z+17)%Z. Proof. pose proof cap_t as A. rewrite ka_z in A. clear - A. lia. Qed.
Lemma size_t : lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true. Proof. exact (proj1 (proj2 (proj2 parts5))). Qed.
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Theorem core_low fr0 qe :
 lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (cutZ r+1)%Z last_z start_z size_t) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. pose proof room_c as Ro. pose proof low2c as Bg. unfold startN,endN in *. rewrite (proj1 root_t) in Sf,Gr,Ro,Bg.
 destruct third_t as (Th & Wd).
 refine (line_from_low lowa lowb (S (S z)) z m _ hh rc cb _ _ _ _ _ _ _ all 3 fr0 qe src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
   Lf low1 Bg Th Wd Ro Pa Near Zero Sf orbit_t again_t shape_t count_t _ Gr Start Run Out Hand).
 exact link_t.
Qed.
End Steps.
End Level.
Lemma fiveO N r : baseO N r=true -> 5<=N.
Proof. intro T. unfold baseO,headO,classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Theorem low_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> lowLine N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold lowLine in H. repeat rewrite lazy_and in H. destruct H as ((Ps & B) & T). destruct (big N (fiveO N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _). pose proof (ka7 z r T) as K7. pose proof (turn_t z r T) as Tu.
 unfold stopT in B. destruct (lS r) eqn:ES;try discriminate Ps.
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   refine (core_low z r T src dst0 Start Run En _ _ (lin3xs6_z_x32_one.pass_oneF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.one_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_one _ K9 K41:lin3xs6_z_x32_one.qeOne _=_). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   refine (core_low z r T src dst0 Start Run En _ _ (lin3xs6_z_x07_cross.pass_twoF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.two_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3ya0_z_w48_c_y01g_num.short_ok _ _ K9 Tu B) as (S1 & S2).
   refine (core_low z r T src dst0 Start Run En _ _ (lin3xs6_z_x07_short.pass_shortF _ K41 K9 Ga S1 S2) _). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   exact (core_low z r T src dst0 Start Run En _ _ (lin3xs6_z_x28_full.pass_fullF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.fullb_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   exact (core_low z r T src dst0 Start Run En _ _ (lin3xs6_z_x38_three.pass_threeF _ K41 K9 Ga (lin3ya0_z_w48_c_y01h_three.three_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
Qed.
End WidthS.
