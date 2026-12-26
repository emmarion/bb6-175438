(* lin3xk6_level (written by work/lin3xk6/gen_level.py): the checker lineRowL: ordinary root, a pass-route stop, ROW TWO LEANED at its first date (1 mod 4, 8*4^P < price <= 9*4^P, toll not paid before the row ends);
   rowOver old = lineRowL OR old (old any sound line checker); lineRow = over lin3xj2_wide.lineLean.  First argument of every checker = INDEX = level - 4. *)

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
From L3 Require lin3xk6_orbit lin3xk6_pass lin3xg2_branch lin3xj2_wide lin3w48_c_y01h_three lin3x07_cross lin3x32_one lin3x28_full lin3x07_short.
From L3 Require Import lin3xe5_num lin3xe5_level lin3xk6_free lin3xk6_num.
Definition tableTN (N:nat) (r:LineLevel) : bool :=
 rowsTN (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r).
Definition baseTN (N:nat) (r:LineLevel) : bool :=
 stepT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsT32 N r &&& tableTN N r.
Definition passStop (N:nat) (r:LineLevel) : bool := match lS r with
 | CrossFour | MergeLift => false | _ => stopT N r end.
Definition lineRowL (N:nat) (r:LineLevel) : bool := match lR r with Ordinary => passStop N r &&& baseTN N r | _ => false end.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : baseTN N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts5 : stepT r=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (S z) (lQ r) (endZ r) (startZ r)=true /\ rootsT32 N r=true /\ tableTN N r=true.
Proof. pose proof T as H. unfold baseTN in H. repeat rewrite lazy_and in H. tauto. Qed.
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
Lemma table : rowsTN ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (startZ r) (endZ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 parts5)))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : startN<S endN.
Proof. pose proof (proj1 room_s) as H. unfold endN. destruct (lS r);clear - H;lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table startN endN start_z end_z.
Local Notation all := (restRows N (S (S z)) h2x (HfOf D) (qfOf D)).
Local Notation dm := (twoR N m h2x q2).
Local Notation fs := (allFronts (S (S z)) c (qfOf D)).
Definition orbit_t := lin3xk6_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Definition shape_t := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length (dm::all)=3+S z. Proof. exact (count_all N (S (S z)) m h2x q2 (HfOf D) (qfOf D)). Qed.
Definition grow_t := grow_all N _ m h2x q2 c _ _ K ka_z Ch Nm startN endN late Gz.
Definition rows_t := rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti startN endN late Gz cap_t.
Definition guard_t := guard_two N _ m h2x q2 c _ _ K limits Ch Nm Sz.
Definition lean_shape_t := shape_two N _ m h2x q2 c _ _ K limits Ch Nm Sz.
Definition date_t := date_two N _ m h2x q2 c _ _ K Nm.
Lemma last_t : List.last fs (lin3f27_link.FV,3)=(F1,3).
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
Theorem core_pass fr0 qe : lR r=Ordinary -> lS r<>CrossFour -> lS r<>MergeLift ->
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 -> Goal.
Proof.
 intros ER Nf Nl Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (E1:endN=QL) by (unfold endN;destruct (lS r);try reflexivity;contradiction). assert (E2:endZ r=lQ r) by (rewrite <-end_z,E1;exact last_z).
 assert (E3:slotE (lS r)=0%Z) by (destruct (lS r);try reflexivity;contradiction).
 pose proof size_t as Si. rewrite E2,E3 in Si. pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (startZ r) last_z start_z Si) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. rewrite E1 in Zero,Gr.
 destruct (ordinary_t ER) as (T0 & RD). assert (Es:startN=C) by (unfold startN;rewrite ER;reflexivity). rewrite Es in Sf,Gr.
 destruct date_t as (Um & Hh & B129).
 exact (lin3xk6_pass.line_from_passN lowa lowb (S (S z)) z m (lT r) 80 hh rc cb _ _ _ _ _ _ _ _ _ all fs 3 fr0 qe src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
  Lf low1 low2 T0 RD room_c Pa Near Zero Sf eq_refl orbit_t shape_t count_t (eq_sym (lin3xk6_orbit.below_two N)) B129 lean_shape_t Um Hh
  (fun f0 lo hi=>guard_t 10%Z f0 lo hi ltac:(clear;lia)) rows_t last_t Gr Start Run Out Hand).
Qed.
End Steps.
End Level.
Lemma five N r : baseTN N r=true -> 5<=N.
Proof. intro T. unfold baseTN,classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Lemma big N : 5<=N -> exists z,N=S (S (S (S z))). Proof. intro H. exists (N-4). clear - H. lia. Qed.
Lemma facts_n N r : baseTN N r=true -> lin3w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Proof.
 intro T. destruct (big N (five N r T)) as (z & E). subst N. pose proof (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _). exact (conj (turn_t z r T) (conj K9 K41)).
Qed.
Section Low.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst).
Theorem line_passN fr0 qe : baseTN N r=true -> lR r=Ordinary -> lS r<>CrossFour -> lS r<>MergeLift ->
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 -> Goal.
Proof.
 intros T ER Nf Nl Pa Near. destruct (big N (five N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (core_pass z r T src dst0 Start Run En fr0 qe ER Nf Nl Pa Near).
Qed.
Theorem lineRowL_step : lineRowL N r=true -> Goal.
Proof.
 intro H. unfold lineRowL in H. destruct (lR r) eqn:ER;try discriminate H. apply lazy_and in H. destruct H as (B & T). destruct (facts_n N r T) as (Tu & K9 & K41).
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 unfold passStop,stopT in B. destruct (lS r) eqn:ES;try discriminate B.
 - pose proof B as F. unfold lin3w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   refine (line_passN _ _ T ER ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x32_one.pass_oneF _ K41 K9 Ga (lin3w48_c_y01g_num.one_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_one _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   refine (line_passN _ _ T ER ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x07_cross.pass_twoF _ K41 K9 Ga (lin3w48_c_y01g_num.two_ok _ _ K7 Tu B)) _).
   rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3w48_c_y01g_num.short_ok _ _ K9 Tu B) as (S1 & S2).
   refine (line_passN _ _ T ER ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x07_short.pass_shortF _ K41 K9 Ga S1 S2) _). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   exact (line_passN _ _ T ER ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x28_full.pass_fullF _ K41 K9 Ga (lin3w48_c_y01g_num.fullb_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
 - pose proof B as F. unfold lin3w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   exact (line_passN _ _ T ER ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) (lin3x38_three.pass_threeF _ K41 K9 Ga (lin3w48_c_y01h_three.three_ok _ _ K9 Tu B)) (lin3x31_line.qe_near _)).
Qed.
End Low.
Theorem lineRowL_level : lin3xg2_branch.levelSound lineRowL.
Proof. intros N r src dst0 Start Run En H. exact (lineRowL_step N r src dst0 Start Run En H). Qed.
(* over any sound line checker *)
Definition rowOver (old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if lineRowL N r then true else old N r.
Theorem rowOver_level old : lin3xg2_branch.levelSound old -> lin3xg2_branch.levelSound (rowOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold rowOver in H. destruct (lineRowL N r) eqn:E;[exact (lineRowL_level N r src dst0 Start Run En E)|].
 exact (Old N r src dst0 Start Run En H).
Qed.
Theorem rowOver_keep old N r : old N r=true -> rowOver old N r=true.
Proof. intro H. unfold rowOver. destruct (lineRowL N r);[reflexivity|exact H]. Qed.
Theorem rowOver_new old N r : lineRowL N r=true -> rowOver old N r=true.
Proof. intro H. unfold rowOver. rewrite H. reflexivity. Qed.
(* over the widest line checker so far, lin3xj2_wide.lineLean *)
Definition lineRow : nat->LineLevel->bool := rowOver lin3xj2_wide.lineLean.
Theorem lineRow_level : lin3xg2_branch.levelSound lineRow.
Proof. exact (rowOver_level _ lin3xj2_wide.lineLean_level). Qed.
Theorem lineRow_keep N r : lin3xj2_wide.lineLean N r=true -> lineRow N r=true.
Proof. exact (rowOver_keep _ N r). Qed.
(* the fast form, for vm *)
Definition baseFN (N:nat) (r:LineLevel) : bool :=
 stepT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsT32 N r &&&
 rowsFN (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r).
Lemma base_eqN N r : baseFN N r=baseTN N r. Proof. unfold baseFN,baseTN,tableTN. rewrite rows_lN. reflexivity. Qed.
Definition lineRowLF (N:nat) (r:LineLevel) : bool := match lR r with Ordinary => passStop N r &&& baseFN N r | _ => false end.
Theorem lineRowL_eq N r : lineRowLF N r=lineRowL N r. Proof. unfold lineRowLF,lineRowL. rewrite base_eqN. reflexivity. Qed.
