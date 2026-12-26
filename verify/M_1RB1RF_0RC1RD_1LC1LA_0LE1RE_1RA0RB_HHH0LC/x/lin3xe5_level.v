(* lin3xe5_level (written by work/lin3xe5/gen_level.py): the uncapped line checker (lin3ex6u_level) with two weaker tests, and the four-turn stop over any root (lin3xe1_wire).
   - emptyT32: the contact of an empty root is allowed up to AP itself;  - rowsT1: a cut row's toll is asked at u/2-1 (or u/2-2), not only at u/2-2.
   First argument of every checker here = INDEX = level - 4.  lineY_level is the level step; lineY_keep: whatever lin3xe1_wire.lineX accepts, lineY accepts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_base lin3ex6u_fast lin3ex6u_s_four lin3ex6u_s_lean lin3ex6u_s_lift lin3ex6u_s_pass lin3ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3v20_lfour lin3w10_line lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x03_ltwo lin3x03_mid lin3x07_cross lin3x07_four lin3x07_short lin3x07_site lin3x08_ready lin3x10_leanroot lin3x28_full lin3x31_empty lin3x31_line lin3x32_frame lin3x32_line lin3x32_one lin3x38_three lin3x91_num lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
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
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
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
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3x07_short.qeShort.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
From L3 Require Import lin3ex6u_base.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From L3 Require lin3xe1_wire lin3xe5_root lin3xe5_rows lin3xe5_orbit.
From L3 Require Import lin3xe5_free lin3xe5_num.
Definition rootT32 (N:nat) (r:LineLevel) : bool :=
 match lR r,lT r with
 | Ordinary,_ => lin3x91_num.rootT (level N) (lM r) (lT r)
 | Lean,O => lin3w48_c_y01g_num.seedT (level N) &&& lin3w48_c_y01g_num.leanT (level N) (2*lM r+5)
 | Empty,O => lin3w48_c_y01g_num.seedT (level N) &&& lin3xe5_root.emptyT32 (level N) (2*lM r+5)
 | Empty,2 => lin3w48_c_y01g_num.seedT (level N) &&& lin3xe5_root.emptyT32 (level N) (2*lM r+6)
 | _,_ => false end.
Definition rootsT32 (N:nat) (r:LineLevel) : bool :=
 lin3w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (startZ r) (lQ r) &&& lin3w48_c_y01g_num.zeroT0 (level N) (endZ r) &&& rootT32 N r.
Definition tableT1 (N:nat) (r:LineLevel) : bool :=
 rowsT1 (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r).
Definition baseT32 (N:nat) (r:LineLevel) : bool :=
 stepT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsT32 N r &&& tableT1 N r.
Definition lineT32 (N:nat) (r:LineLevel) : bool := stopT N r &&& baseT32 N r.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : baseT32 N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts5 : stepT r=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (S z) (lQ r) (endZ r) (startZ r)=true /\ rootsT32 N r=true /\ tableT1 N r=true.
Proof. pose proof T as H. unfold baseT32 in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma class_all : ((1<=z /\ 9<=ka<=ka /\ ka mod 4=1 /\ 1000+4*ka<=m /\ Z.of_nat m=lM r)%nat /\ liftsAt ka) /\ (Z.of_nat ka<=1072000000)%Z.
Proof.
 pose proof (proj1 (proj2 parts5)) as H. unfold classT in H. repeat rewrite lazy_and in H. destruct H as ((((A & O) & B) & E) & F).
 apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F. pose proof (Z2Nat.id (lM r) ltac:(clear - F;lia)) as V.
 assert (K:9<=ka) by (unfold level;clear - A;lia).
 split;[|exact B]. split;[repeat split;[clear - A;lia|exact K|apply le_n|exact E|clear - V F;lia|exact V]|]. exact (lin3ex6_open.ready_of _ O).
Qed.
Definition class_ok := proj1 class_all.
Lemma cap_t : (Z.of_nat ka<=1072000000)%Z. Proof. exact (proj2 class_all). Qed.
Lemma ka_z : ka=S (S z)+6. Proof. unfold level. clear. lia. Qed.
Let V : Z.of_nat m=lM r := proj2 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Let K : 9<=ka<=ka := proj1 (proj2 (proj1 class_ok)).
Let Lf := proj2 class_ok.
Lemma ka7 : 7<=ka. Proof. pose proof (proj1 K) as A. clear - A. lia. Qed.
Lemma cut_z : Z.of_nat C=cutZ r.
Proof. pose proof V as W. unfold lin3x03_mid.cutDate,cutZ. clear - W. lia. Qed.
Definition startN : nat := match lR r with Ordinary => C | _ => S C end.
Definition endN : nat := match lS r with MergeLift => S QL | _ => QL end.
Lemma start_z : Z.of_nat startN=startZ r.
Proof. pose proof cut_z as W. unfold startN,startZ. destruct (lR r);clear - W;lia. Qed.
Lemma turn_t : lin3w48_c_y01g_num.turnT ka (lQ r)=true.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT32 in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3w48_c_y01g_num.turn_ok _ _ turn_t)). Qed.
Lemma end_z : Z.of_nat endN=endZ r.
Proof. pose proof last_z as W. unfold endN,endZ. destruct (lS r);clear - W;lia. Qed.
Lemma room_s : startN<QL /\ forall Q,Q<startN -> lin3h05_origin.roomAtO true N Q.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT32 in H. repeat rewrite lazy_and in H. destruct H as (((_ & E) & _) & _).
 exact (lin3w48_c_y01g_num.room_ok N startN (startZ r) (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z E).
Qed.
Lemma cut_le : C<=startN. Proof. unfold startN. destruct (lR r);clear;lia. Qed.
Lemma room_c Q : Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). pose proof cut_le as A. clear - H A. lia. Qed.
Lemma zero_t : (lin3e573_order.valueAt (d0 N) (r0 N) endN 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT32 in H. repeat rewrite lazy_and in H. destruct H as ((_ & F) & _).
 exact (lin3w48_c_y01g_num.zero_ok ka endN (endZ r) ka7 end_z F).
Qed.
Lemma root_t : rootT32 N r=true.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT32 in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma even0 : 2*S (2*m+5)=lin3x03_mid.cutDate m 0. Proof. unfold lin3x03_mid.cutDate. clear. lia. Qed.
Lemma even2 : 2*S (2*m+6)=lin3x03_mid.cutDate m 2. Proof. unfold lin3x03_mid.cutDate. clear. lia. Qed.
Lemma ordinary_t : lR r=Ordinary -> lT r<=3 /\ lin3x07_site.rootDatesV N C.
Proof.
 intro E. pose proof root_t as H. pose proof (proj1 room_s) as L. unfold rootT32,startN in *. rewrite E in H,L.
 destruct (lin3x91_num.root_ok ka m (lM r) (lT r) ka7 V H) as (T0 & (L1 & L2) & L3).
 split;[exact T0|exact (conj L1 (conj L2 (conj L3 L)))].
Qed.
Lemma lean_t : lR r=Lean -> lT r=0 /\ lin3x10_leanroot.leanRootAt N m /\
 (8*4^Z.of_nat (upperP ka)<lin3e573_order.valueAt (d0 N) (r0 N) (4*m+12) (lin3e259_index.markerAt 2 (4*m+12))<=9*4^Z.of_nat (upperP ka))%Z.
Proof.
 intro E. pose proof root_t as H. pose proof (proj1 room_s) as L. unfold rootT32,startN in *. rewrite E in H,L. destruct (lT r) as [|x];[|discriminate H]. split;[reflexivity|].
 apply lazy_and in H. destruct H as (Se & H).
 destruct (lin3w48_c_y01g_num.lean_ok ka (2*m+5) (2*lM r+5)%Z ka7 ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le & Ba).
 assert (E0:2*S (2*m+5)=4*m+12) by (clear;lia). rewrite E0 in Li,Ov,Le,Ba. unfold lin3x03_mid.cutDate in L.
 split;[|exact Ba]. split;[exact Li|]. split;[exact Ov|]. split;[exact Le|]. clear - L. lia.
Qed.
Lemma empty_t : lR r=Empty -> (lT r=0 \/ lT r=2) /\ lin3x31_empty.emptyRootAt N m (lT r).
Proof.
 intro E. pose proof root_t as H. pose proof (proj1 room_s) as L. unfold rootT32,startN in *. rewrite E in H,L.
 destruct (lT r) as [|[|[|x]]];try discriminate H;apply lazy_and in H;destruct H as (Se & H).
 - split;[left;reflexivity|].
   destruct (lin3xe5_root.empty_ok32 ka (2*m+5) (2*lM r+5)%Z ka7 ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le). rewrite even0 in Li,Ov,Le.
   exact (conj Li (conj Ov (conj Le L))).
 - split;[right;reflexivity|].
   destruct (lin3xe5_root.empty_ok32 ka (2*m+6) (2*lM r+6)%Z ka7 ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le). rewrite even2 in Li,Ov,Le.
   exact (conj Li (conj Ov (conj Le L))).
Qed.
Lemma limit_c Q : Q<C -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof.
 intro H. destruct (lR r) eqn:E.
 - exact (proj1 (proj2 (ordinary_t E)) Q H).
 - destruct (lean_t E) as (E0 & (Li & _) & _). apply Li. rewrite E0 in H. unfold lin3x03_mid.cutDate in H. clear - H. lia.
 - exact (proj1 (proj2 (empty_t E)) Q H).
Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply limit_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply room_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsT1 ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (startZ r) (endZ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 parts5)))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : startN<S endN.
Proof. pose proof (proj1 room_s) as H. unfold endN. destruct (lS r);clear - H;lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table startN endN start_z end_z.
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Definition orbit_t := lin3xe5_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Definition shape_t := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite count_all. reflexivity. Qed.
Definition grow_t := grow_all N _ m h2x q2 c _ _ K ka_z Ch startN endN late Gz.
Definition rows_t f0 := rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti startN endN late Gz cap_t f0.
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
Lemma low2 : 2*(8*level N+64)<=4*m+11. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low2a a : 2*(8*level N+64)<=4*m+12+a. Proof. pose proof low2 as B. clear - B. lia. Qed.
Lemma low2b : 2*(8*level N+64)<=4*m+13. Proof. pose proof low2 as B. clear - B. lia. Qed.
Lemma low2c : 2*(8*level N+64)<=C. Proof. pose proof low2 as B. unfold lin3x03_mid.cutDate. clear - B. lia. Qed.
Lemma low3 : (Z.of_nat z+17<=1073741824)%Z. Proof. pose proof cap_t as A. rewrite ka_z in A. clear - A. lia. Qed.
Lemma size_t : lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (S z) (lQ r) (endZ r) (startZ r)=true. Proof. exact (proj1 (proj2 (proj2 parts5))). Qed.
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst).
Theorem core_pass fr0 qe : lS r<>CrossFour -> lS r<>MergeLift ->
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 -> Goal.
Proof.
 intros Nf Nl Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (E1:endN=QL) by (unfold endN;destruct (lS r);try reflexivity;contradiction). assert (E2:endZ r=lQ r) by (rewrite <-end_z,E1;exact last_z).
 assert (E3:slotE (lS r)=0%Z) by (destruct (lS r);try reflexivity;contradiction).
 pose proof size_t as Si. rewrite E2,E3 in Si. pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (startZ r) last_z start_z Si) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. rewrite E1 in Zero,Gr. destruct (lR r) eqn:ER.
 - destruct (ordinary_t ER) as (T0 & RD). assert (Es:startN=C) by (unfold startN;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
   exact (lin3ex6u_s_pass.line_from_pass lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
    Lf low1 low2 T0 RD room_c Pa Near Zero Sf orbit_t shape_t count_t (rows_t (lin3x32_line.slotFront (lT r))) (last_t _) Gr Start Run Out Hand).
 - destruct (lean_t ER) as (T0 & RD & Ba). assert (Es:startN=4*m+13) by (unfold startN;rewrite ER,T0;unfold lin3x03_mid.cutDate;clear;lia). rewrite Es in Sf,Gr.
   assert (Ro:forall Q,Q<4*m+12 -> lin3h05_origin.roomAtO true N Q) by (intros Q H;apply room_c;rewrite T0;unfold lin3x03_mid.cutDate;clear - H;lia).
   exact (lin3ex6u_s_lean.line_from_lean lowa lowb (S (S z)) z m _ hh rc cb fr0 qe _ _ _ _ _ _ _ all fs 3 src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
    Lf low1 (eq_ind _ (fun x=>_<=x) (low2a 0) _ (Nat.add_0_r _)) RD Ba Ro Pa Near Zero Sf orbit_t shape_t count_t (rows_t FV) (last_t _) Gr Start Run Out Hand).
 - destruct (empty_t ER) as (T0 & RD). assert (Es:startN=S C) by (unfold startN;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
   exact (line_from_pass_empty lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
    Lf low1 low2c T0 RD room_c Pa Near Zero Sf orbit_t shape_t count_t (rows_t (emptyFront (lT r))) (last_t _) Gr Start Run Out Hand).
Qed.
Theorem core_four : lS r=CrossFour -> lin3v20_lfour.fourBand N -> Goal.
Proof.
 intros ES Fo. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (ER:lR r=Ordinary) by (pose proof (proj1 parts5) as H;unfold stepT in H;rewrite ES in H;destruct (lR r);[reflexivity|discriminate H|discriminate H]).
 destruct (ordinary_t ER) as (T0 & RD). assert (Es:startN=C) by (unfold startN;rewrite ER;reflexivity). assert (E1:endN=QL) by (unfold endN;rewrite ES;reflexivity).
 assert (E2:endZ r=lQ r) by (rewrite <-end_z,E1;exact last_z).
 pose proof size_t as Si. rewrite E2,ES in Si. pose proof (lin3w48_c_y01g_num.fours_ok N (S z) startN (lQ r) (startZ r) last_z start_z Si) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. rewrite E1 in Zero,Gr. rewrite Es in Sf,Gr.
 pose proof (lin3x08_ready.ready_ordinary N _ ka7 RD) as Rd. pose proof RD as (Lim & _ & _ & Late).
 destruct (lin3w10_line.root_window N (S z) C all ltac:(unfold level;clear;lia) Sf Gr) as (Lo & Hi).
 destruct (lin3x32_line.ordinary_guard N m (lT r) QL F1 _ _ T0 ka7 Rd Lim (Nat.lt_le_incl _ _ Late) Zero low2 ltac:(discriminate) Lo Hi) as (Sl & Gd).
 exact (lin3ex6u_s_four.line_from_four lowa lowb (S (S z)) z m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs (lin3x32_line.slotFront (lT r),3) 3 src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
  Lf low1 T0 RD room_c Fo Sf orbit_t shape_t count_t Sl Gd (rows_t _) (last_t _) Gr Start Run Out Hand).
Qed.
Theorem core_lift s : lS r=MergeLift -> level N=4*s+5 -> Nat.even s=false -> lin3x07_four.fourLift N -> Goal.
Proof.
 intros ES Ep Ev Fo. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (ER:lR r=Ordinary /\ lT r=2) by (pose proof (proj1 parts5) as H;unfold stepT in H;rewrite ES in H;destruct (lR r);try discriminate H;destruct (lT r) as [|[|[|x]]];try discriminate H;split;reflexivity).
 destruct ER as (ER & T2). destruct (ordinary_t ER) as (T0 & RD). assert (Ec:C=4*m+14) by (rewrite T2;unfold lin3x03_mid.cutDate;clear;lia).
 assert (Es:startN=4*m+14) by (unfold startN;rewrite ER;exact Ec). assert (E1:endN=S QL) by (unfold endN;rewrite ES;reflexivity).
 assert (E2:endZ r=(lQ r+1)%Z) by (unfold endZ;rewrite ES;reflexivity).
 pose proof size_t as Si. rewrite E2,ES in Si. pose proof (lin3w48_c_y01g_num.lifts_size_ok N (S z) startN (lQ r) (startZ r) last_z start_z Si) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. rewrite E1 in Zero,Gr. rewrite Es in Sf,Gr. pose proof room_c as Ro. rewrite Ec in RD,Ro.
 exact (lin3ex6u_s_lift.line_from_lift lowa lowb (S (S z)) z s m 80 hh rc cb _ _ _ _ _ _ _ all fs 3 src dst0 class_low (proj1 (proj1 class_ok)) low3 Ep Ev K
  I I Lf low1 low2b RD Ro Fo Zero Sf orbit_t shape_t count_t (rows_t F1) (last_t _) Gr Start Run Out Hand).
Qed.
End Steps.
End Level.
Lemma five N r : baseT32 N r=true -> 5<=N.
Proof. intro T. unfold baseT32,classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Lemma big N : 5<=N -> exists z,N=S (S (S (S z))). Proof. intro H. exists (N-4). clear - H. lia. Qed.
Lemma facts_n N r : baseT32 N r=true -> lin3w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Proof.
 intro T. destruct (big N (five N r T)) as (z & E). subst N. pose proof (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _). exact (conj (turn_t z r T) (conj K9 K41)).
Qed.
Lemma line_base N r : lineT32 N r=true -> baseT32 N r=true.
Proof. intro H. unfold lineT32 in H. apply lazy_and in H. exact (proj2 H). Qed.
Section Tables.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst).
Theorem line_pass fr0 qe : baseT32 N r=true -> lS r<>CrossFour -> lS r<>MergeLift ->
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 -> Goal.
Proof.
 intros T Nf Nl Pa Near. destruct (big N (five N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (core_pass z r T src dst0 Start Run En fr0 qe Nf Nl Pa Near).
Qed.
Theorem line_level : lineT32 N r=true -> Goal.
Proof.
 intro H. unfold lineT32 in H. apply lazy_and in H. destruct H as (B & T). destruct (facts_n N r T) as (Tu & K9 & K41).
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 unfold stopT in B. destruct (lS r) eqn:ES;[| | | | | | |discriminate B].
 - pose proof B as F. unfold lin3w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   refine (line_pass _ _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x32_one.pass_oneF _ K41 K9 Ga (lin3w48_c_y01g_num.one_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_one _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   refine (line_pass _ _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x07_cross.pass_twoF _ K41 K9 Ga (lin3w48_c_y01g_num.two_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - destruct (big N (five N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En. exact (core_four z r T src dst0 Start Run En ES (lin3w48_c_y01g_num.four_ok _ _ K7 Tu B)).
 - pose proof B as F. unfold lin3w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3w48_c_y01g_num.short_ok _ _ K9 Tu B) as (S1 & S2).
   refine (line_pass _ _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x07_short.pass_shortF _ K41 K9 Ga S1 S2) _). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   exact (line_pass _ _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x28_full.pass_fullF _ K41 K9 Ga (lin3w48_c_y01g_num.fullb_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
 - destruct (lin3w48_c_y01g_num.lift_ok _ _ K9 Tu B) as (S1 & s & S2 & S3).
   destruct (big N (five N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En. exact (core_lift z r T src dst0 Start Run En s ES S2 S3 S1).
 - pose proof B as F. unfold lin3w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   exact (line_pass _ _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x38_three.pass_threeF _ K41 K9 Ga (lin3w48_c_y01h_three.three_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
Qed.
End Tables.
Definition fourPassT32 (N:nat) (r:LineLevel) : bool := lin3w48_c_y01g_num.fourT (level N) (lQ r) &&& baseT32 N (lin3xe1_wire.asPass r).
Section Four.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Theorem line_four_pass32 : fourPassT32 N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intro H. unfold fourPassT32 in H. apply lazy_and in H. destruct H as (B & T).
 destruct (facts_n N (lin3xe1_wire.asPass r) T) as (Tu & K9 & K41). cbn [lin3xe1_wire.asPass lQ] in Tu.
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 pose proof B as F. unfold lin3w48_c_y01g_num.fourT in F. repeat rewrite lazy_and in F.
 pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
 refine (line_pass N (lin3xe1_wire.asPass r) src dst0 Start Run En _ _ T ltac:(discriminate) ltac:(discriminate)
  (lin3x07_cross.pass_fourF _ K41 K9 Ga (lin3w48_c_y01g_num.four_ok _ _ K7 Tu B)) _).
 rewrite (lin3xe1_wire.size_four _ K9 K41). clear. lia.
Qed.
End Four.
Definition lineY (N:nat) (r:LineLevel) : bool := match lS r,lR r with CrossFour,Lean | CrossFour,Empty => fourPassT32 N r | _,_ => lineT32 N r end.
Theorem lineY_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> lineY N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold lineY in H.
 destruct (lS r);try exact (line_level N r src dst0 Start Run En H).
 destruct (lR r);[exact (line_level N r src dst0 Start Run En H)|exact (line_four_pass32 N r src dst0 Start Run En H)|exact (line_four_pass32 N r src dst0 Start Run En H)].
Qed.
(* keeps everything *)
Lemma root_keep N r : lin3ex6u_level.rootT N r=true -> rootT32 N r=true.
Proof.
 unfold rootT32,lin3ex6u_level.rootT. destruct (lR r);[exact (fun H=>H)|exact (fun H=>H)|].
 destruct (lT r) as [|[|[|x]]];try exact (fun H=>H);rewrite !lazy_and;intros (A & B);exact (conj A (lin3xe5_root.empty_keep _ _ B)).
Qed.
Theorem base_keep N r : lin3ex6u_level.baseT N r=true -> baseT32 N r=true.
Proof.
 unfold lin3ex6u_level.baseT,baseT32,lin3ex6u_level.rootsT,rootsT32,tableT,tableT1. rewrite !lazy_and. intros ((A & (B & E)) & F).
 exact (conj (conj A (conj B (root_keep N r E))) (rows_keep _ _ _ _ _ _ _ _ _ _ F)).
Qed.
Theorem lineT_keep N r : lin3ex6u_level.lineT N r=true -> lineT32 N r=true.
Proof. unfold lin3ex6u_level.lineT,lineT32. rewrite !lazy_and. intros (A & B). exact (conj A (base_keep N r B)). Qed.
Theorem lineY_keep N r : lin3xe1_wire.lineX N r=true -> lineY N r=true.
Proof.
 assert (P:lin3xe1_wire.fourPassT N r=true -> fourPassT32 N r=true).
 { unfold lin3xe1_wire.fourPassT,fourPassT32. rewrite !lazy_and. intros (A & B). exact (conj A (base_keep N _ B)). }
 unfold lin3xe1_wire.lineX,lineY. destruct (lS r);try exact (lineT_keep N r). destruct (lR r);[exact (lineT_keep N r)|exact P|exact P].
Qed.
(* the fast form, for vm *)
Definition baseF32 (N:nat) (r:LineLevel) : bool :=
 stepT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsT32 N r &&&
 rowsF1 (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r).
Definition lineYF (N:nat) (r:LineLevel) : bool := match lS r,lR r with
 | CrossFour,Lean | CrossFour,Empty => lin3w48_c_y01g_num.fourT (level N) (lQ r) &&& baseF32 N (lin3xe1_wire.asPass r) | _,_ => stopT N r &&& baseF32 N r end.
Lemma base_eq32 N r : baseF32 N r=baseT32 N r. Proof. unfold baseF32,baseT32,tableT1. rewrite rows_l1. reflexivity. Qed.
Theorem lineY_eq N r : lineYF N r=lineY N r.
Proof. unfold lineYF,lineY,fourPassT32,lineT32. rewrite !base_eq32. reflexivity. Qed.
