(* lin3xg4_level (written by work/lin3xg4/gen_level.py) *)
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
From L3 Require lin3xe1_wire lin3xe5_root lin3xe5_num lin3xe5_level lin3xf2_orbit lin3xf2_level lin3xg4_num lin3xg4_step.
From L3 Require Import lin3xf2_free lin3xf2_num.
(* lineR = lin3xf2_level.lineM plus one root class: the MISSING root of the MERGE class at the ODD date 4m+13, written as  lR = Lean, lT = 1  (a pattern every earlier checker refuses).
   First argument N of a checker = INDEX = level - 4; the number tests inside get the LEVEL VALUE (level N).  Any stop on the pass route (all but MergeLift). *)
Definition passStop (s:stopKind) : bool := match s with MergeLift => false | OtherPass => false | _ => true end.
Definition mergeBase (N:nat) (r:LineLevel) (rows:bool) : bool :=
 Nat.eqb (lT r) 1 &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&&
 lin3w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutZ r+1) (lQ r) &&& lin3w48_c_y01g_num.zeroT0 (level N) (lQ r) &&&
 lin3xg4_num.mergeT (level N) (2*lM r+6) &&& rows.
Definition rowsR (N:nat) (r:LineLevel) : bool :=
 rowsM (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition mergeLineT (N:nat) (r:LineLevel) : bool := passStop (lS r) &&& stopT N r &&& mergeBase N r (rowsR N r).
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : mergeBase N r (rowsR N r)=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m 1).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts : lT r=1 /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true /\ lin3w48_c_y01g_num.turnT ka (lQ r)=true /\
 lin3w48_c_y01g_num.roomT ka (cutZ r+1) (lQ r)=true /\ lin3w48_c_y01g_num.zeroT0 ka (lQ r)=true /\ lin3xg4_num.mergeT ka (2*lM r+6)=true /\ rowsR N r=true.
Proof. pose proof T as H. unfold mergeBase in H. repeat rewrite lazy_and in H. rewrite Nat.eqb_eq in H. tauto. Qed.
Lemma class_all : ((1<=z /\ 9<=ka<=ka /\ ka mod 4=1 /\ 1000+4*ka<=m /\ Z.of_nat m=lM r)%nat /\ liftsAt ka) /\ (Z.of_nat ka<=1072000000)%Z.
Proof.
 pose proof (proj1 (proj2 parts)) as H. unfold classT in H. repeat rewrite lazy_and in H. destruct H as ((((A & O) & B) & E) & F).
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
Proof. pose proof V as W. unfold lin3x03_mid.cutDate,cutZ. rewrite (proj1 parts). clear - W. lia. Qed.
Definition startN : nat := 4*m+14.
Lemma start_z : Z.of_nat startN=(cutZ r+1)%Z.
Proof. pose proof cut_z as W. unfold startN,lin3x03_mid.cutDate in *. clear - W. lia. Qed.
Lemma turn_t : lin3w48_c_y01g_num.turnT ka (lQ r)=true. Proof. exact (proj1 (proj2 (proj2 (proj2 parts)))). Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3w48_c_y01g_num.turn_ok _ _ turn_t)). Qed.
Lemma room_s : startN<QL /\ forall Q,Q<startN -> lin3h05_origin.roomAtO true N Q.
Proof. exact (lin3w48_c_y01g_num.room_ok N startN _ (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z (proj1 (proj2 (proj2 (proj2 (proj2 parts)))))). Qed.
Lemma room_c Q : Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). unfold startN,lin3x03_mid.cutDate in *. clear - H. lia. Qed.
Lemma zero_t : (lin3e573_order.valueAt (d0 N) (r0 N) QL 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof. exact (lin3w48_c_y01g_num.zero_ok ka QL (lQ r) ka7 last_z (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 parts))))))). Qed.
Lemma root_ok : lin3x10_good.mergeRootW N m.
Proof.
 apply (lin3xg4_num.mergeRoot_ok N m (2*lM r+6) ka7 ltac:(pose proof V as W;clear - W;lia) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 parts)))))))).
 pose proof (proj1 room_s) as H. unfold startN in H. exact H.
Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply (proj1 root_ok). clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply room_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsM ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (cutZ r+1) (lQ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 parts))))))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ks := kinds_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : startN<S QL. Proof. pose proof (proj1 room_s) as H. clear - H. lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table startN QL start_z last_z.
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFrontsM (kindZ (idx (lU r)) D) (S (S z)) q2 (qfOf D)).
Definition orbit_t := lin3xf2_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Definition shape_t := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite count_all. reflexivity. Qed.
Definition grow_t := grow_all N _ m h2x q2 c _ _ K ka_z Ch startN QL late Gz.
Definition rows_t f0 := rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti _ Ks startN QL late Gz cap_t f0.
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
Lemma low3 : (Z.of_nat z+17<=1073741824)%Z. Proof. pose proof cap_t as A. rewrite ka_z in A. clear - A. lia. Qed.
Lemma low2m : 2*(8*level N+64)<=4*m+13. Proof. pose proof low2 as B. clear - B. lia. Qed.
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Theorem core_merge fr0 qe :
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (cutZ r+1) last_z start_z (proj1 (proj2 (proj2 parts)))) as Sf.
 assert (Ro:forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true N Q) by (intros Q H;apply (proj2 room_s);unfold startN;clear - H;lia).
 exact (lin3xg4_step.line_from_merge lowa lowb (S (S z)) z m _ hh rc cb fr0 qe _ _ _ _ _ _ _ all fs 3 src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
   Lf low1 low2m root_ok Ro Pa Near zero_t Sf orbit_t shape_t count_t (rows_t F1) (last_t _) grow_t Start Run Out Hand).
Qed.
End Steps.
End Level.
(* every stop on the pass route is a pass whose end count is within 8 of qeShort *)
Theorem stop_pass N r : 9<=level N -> level N mod 4=1 -> lin3w48_c_y01g_num.turnT (level N) (lQ r)=true -> passStop (lS r)=true -> stopT N r=true ->
 exists fr0 qe,lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe /\ qeShort N<=qe<=qeShort N+8.
Proof.
 intros K9 K41 Tu P B. assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 unfold stopT in B. destruct (lS r);cbn in P;try discriminate P;clear P.
 - pose proof B as F. unfold lin3w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   do 2 eexists. split;[exact (lin3x32_one.pass_oneF _ K41 K9 Ga (lin3w48_c_y01g_num.one_ok _ _ K7 Tu B))|].
   rewrite (lin3x32_one.size_one _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   do 2 eexists. split;[exact (lin3x07_cross.pass_twoF _ K41 K9 Ga (lin3w48_c_y01g_num.two_ok _ _ K7 Tu B))|].
   rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.fourT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   do 2 eexists. split;[exact (lin3x07_cross.pass_fourF _ K41 K9 Ga (lin3w48_c_y01g_num.four_ok _ _ K7 Tu B))|].
   rewrite (lin3xe1_wire.size_four _ K9 K41). clear. lia.
 - pose proof B as F. unfold lin3w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3w48_c_y01g_num.short_ok _ _ K9 Tu B) as (S1 & S2).
   do 2 eexists. split;[exact (lin3x07_short.pass_shortF _ K41 K9 Ga S1 S2)|]. split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   do 2 eexists. split;[exact (lin3x28_full.pass_fullF _ K41 K9 Ga (lin3w48_c_y01g_num.fullb_ok _ _ K9 Tu B))|exact (lin3x31_line.qe_near _)].
 - pose proof B as F. unfold lin3w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   do 2 eexists. split;[exact (lin3x38_three.pass_threeF _ K41 K9 Ga (lin3w48_c_y01h_three.three_ok _ _ K9 Tu B))|exact (lin3x31_line.qe_near _)].
Qed.
Theorem merge_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> mergeLineT N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold mergeLineT in H. repeat rewrite lazy_and in H. destruct H as ((P & B) & T).
 assert (N5:5<=N) by (unfold mergeBase,classT in T;repeat rewrite lazy_and in T;apply Nat.leb_le;tauto).
 assert (E:exists z,N=S (S (S (S z)))) by (exists (N-4);clear - N5;lia). destruct E as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 destruct (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _).
 destruct (stop_pass _ r K9 K41 (turn_t z r T) P B) as (fr0 & qe & Pa & Near).
 exact (core_merge z r T src dst0 Start Run En fr0 qe Pa Near).
Qed.
Definition lineR (N:nat) (r:LineLevel) : bool := match lR r,lT r with Lean,1 => mergeLineT N r | _,_ => lin3xf2_level.lineM N r end.
Theorem lineR_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> lineR N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold lineR in H.
 destruct (lR r);try exact (lin3xf2_level.lineM_level N r src dst0 Start Run En H).
 destruct (lT r) as [|[|x]];try exact (lin3xf2_level.lineM_level N r src dst0 Start Run En H).
 exact (merge_level N r src dst0 Start Run En H).
Qed.
(* lineM refuses every record of the new pattern, so nothing is lost *)
Lemma refused_before N r : lR r=Lean -> lT r=1 -> lin3xf2_level.lineM N r=false.
Proof.
 intros E1 E2. assert (B:forall r',lR r'=Lean -> lT r'=1 -> lin3xf2_level.baseM N r'=true -> False).
 { intros r' R1 R2 H. unfold lin3xf2_level.baseM,lin3xe5_level.rootsT32 in H. repeat rewrite lazy_and in H.
   assert (X:lin3xe5_level.rootT32 N r'=true) by tauto. unfold lin3xe5_level.rootT32 in X. rewrite R1,R2 in X. discriminate X. }
 destruct (lin3xf2_level.lineM N r) eqn:H;[exfalso|reflexivity].
 unfold lin3xf2_level.lineM in H. rewrite E1 in H.
 destruct (lS r);unfold lin3xf2_level.lineTM,lin3xf2_level.fourPassM in H;apply lazy_and in H;destruct H as (_ & H);
  first [exact (B r E1 E2 H)|exact (B (lin3xe1_wire.asPass r) E1 E2 H)].
Qed.
Theorem lineR_keep N r : lin3xf2_level.lineM N r=true -> lineR N r=true.
Proof.
 intro H. unfold lineR. destruct (lR r) eqn:E1;try exact H. destruct (lT r) as [|[|x]] eqn:E2;try exact H.
 rewrite (refused_before N r E1 E2) in H. discriminate H.
Qed.
(* the fast form, for vm *)
Definition mergeLineF (N:nat) (r:LineLevel) : bool := passStop (lS r) &&& stopT N r &&& mergeBase N r
 (rowsMF (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r)).
Definition lineRF (N:nat) (r:LineLevel) : bool := match lR r,lT r with Lean,1 => mergeLineF N r | _,_ => lin3xf2_level.lineMF N r end.
Theorem lineR_eq N r : lineRF N r=lineR N r.
Proof.
 unfold lineRF,lineR,mergeLineF,mergeLineT,rowsR. rewrite rows_eqM,lin3xf2_level.lineM_eq. reflexivity.
Qed.
