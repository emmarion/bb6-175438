From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e35_kap lin3e41_fin lin3e41_tow lin3e565_seed lin3e573_order lin3e584_row lin3e659_bound lin3e707_token lin3e83_law lin3e93_sweep lin3e9_unit lin3ex6_open lin3ex6u_base lin3ex6u_fast lin3ex6u_level lin3ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3exe_level lin3exe_zline lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h92_meter lin3h94_tail lin3i20_start lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3w48_c_y01g_num lin3x03_ltwo lin3x03_mid lin3x07_four lin3x07_site lin3x32_frame lin3x32_line lin3x91_num lin3xb4_cap lin3y01h_cap lin3y03_num.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e227_upper.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition tollZA : Z := (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*16336)%Z.
Definition tollZC : Z := (3*lin3i20_start.cL20*4096)%Z.
Definition rootsZ (N:nat) (r:LineLevel) : bool :=
 lin3w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (startZ r) (lQ r) &&& lin3w48_c_y01g_num.zeroT0 (level N) (lQ r) &&&
 lin3y03_num.geT (level N) (lQ r) tollZC tollZA &&& lin3y03_num.ltT (level N) (lQ r) 40960 1 &&& lin3ex6u_level.rootT N r.
Definition zeroBase (N:nat) (r:LineLevel) : bool :=
 lin3exe_level.stepL r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsZ N r &&& tableT N r.
Definition liftZero (N:nat) (r:LineLevel) : bool := stopT N r &&& zeroBase N r.
Lemma growB_succ u m P : growB u (m+1) P=(growB u m P+(P+4))%Z.
Proof. unfold growB. ring. Qed.
Theorem grow0 n M m h2x q2 c Hf qf CR QL : 9<=level n<=level n -> level n=M+6 -> lin3ex6u_y01h_rows.rowChain M m h2x q2 c Hf qf -> CR<S QL ->
 growthZ (Z.of_nat (P0K (level n))) M (Z.of_nat CR) (Z.of_nat (S QL)) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mf h2x Hf j)) ->
 rowsGrow (allRows n M m h2x q2 Hf qf)+rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QL)+(upperP (level n)+3)
  <=8*dP (lin3e584_row.profile (level n) M).
Proof.
 intros K EM Ch Late Gz.
 apply Nat2Z.inj_le. unfold allRows,twoR. rewrite grow_cons,!Nat2Z.inj_add,Nat2Z.inj_mul,(top_row n M),(size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (grow_words n M m h2x q2 c Hf qf K EM Ch (S M) 0 (le_n _)) as A.
 pose proof (grow_one (lin3e41_fin.d3K (level n) 80 80 0) (@lin3h22_values.amountAt true (level n) 0) (dt2 h2x q2) (S m) (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ (proj1 Ch)))) as B. rewrite (size_two n M K EM) in B.
 pose proof (grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QL) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)) in C. rewrite up_z in C.
 pose proof (up_z n) as U.
 change (lin3e565_seed.thirdDate h2x+q2) with (dt2 h2x q2). pose proof Gz as G. unfold growthZ in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in B.
 rewrite growB_succ in G.
 change (Z.of_nat 8) with 8%Z. change (Z.of_nat 3) with 3%Z. revert A B C G U.
 generalize (rowsGrow (lin3ex6u_y01h_orbit.wordC n h2x Hf qf 0 (S M))) (rowGrow (lin3e41_fin.d3K (level n) 80 80 0) (@lin3h22_values.amountAt true (level n) 0) (dt2 h2x q2) (S m))
   (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QL)) (upperP (level n)). intros a b g w.
 generalize (growS (Z.of_nat (P0K (level n))) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mf h2x Hf j)) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+1) (sizeZ (Z.of_nat (P0K (level n))) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat (S QL)) (8*Z.of_nat (P0K (level n))+16)) (sizeZ (Z.of_nat (P0K (level n))) (S (S M))). clear. intros. lia.
Qed.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : zeroBase N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts : lin3exe_level.stepL r=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (S z) (lQ r) (endZ r) (startZ r)=true /\ rootsZ N r=true /\ tableT N r=true.
Proof. pose proof T as H. unfold zeroBase in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma roots : lin3w48_c_y01g_num.turnT ka (lQ r)=true /\ lin3w48_c_y01g_num.roomT ka (startZ r) (lQ r)=true /\ lin3w48_c_y01g_num.zeroT0 ka (lQ r)=true /\
 lin3y03_num.geT ka (lQ r) tollZC tollZA=true /\ lin3y03_num.ltT ka (lQ r) 40960 1=true /\ lin3ex6u_level.rootT N r=true.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts)))) as H. unfold rootsZ in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma class_all : ((1<=z /\ 9<=ka<=ka /\ ka mod 4=1 /\ 1000+4*ka<=m /\ Z.of_nat m=lM r)%nat /\ liftsAt ka) /\ (Z.of_nat ka<=1072000000)%Z.
Proof.
 pose proof (proj1 (proj2 parts)) as H. unfold classT in H. repeat rewrite lazy_and in H. destruct H as ((((A & O) & B) & E) & F).
 apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F. pose proof (Z2Nat.id (lM r) ltac:(clear - F;lia)) as V.
 assert (K:9<=ka) by (unfold level;clear - A;lia).
 split;[|exact B]. split;[repeat split;[clear - A;lia|exact K|apply le_n|exact E|clear - V F;lia|exact V]|]. exact (lin3ex6_open.ready_of _ O).
Qed.
Lemma step_ok : lS r=MergeLift /\ lR r=Ordinary.
Proof. pose proof (proj1 parts) as H. unfold lin3exe_level.stepL in H. destruct (lS r);try discriminate H. destruct (lR r);try discriminate H. split;reflexivity. Qed.
Definition class_ok := proj1 class_all.
Lemma cap_t : (Z.of_nat ka<=1072000000)%Z. Proof. exact (proj2 class_all). Qed.
Lemma ka_z : ka=S (S z)+6. Proof. unfold level. clear. lia. Qed.
Let V : Z.of_nat m=lM r := proj2 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Let K : 9<=ka<=ka := proj1 (proj2 (proj1 class_ok)).
Let Lf := proj2 class_ok.
Lemma ka7 : 7<=ka. Proof. pose proof (proj1 K) as A. clear - A. lia. Qed.
Lemma cut_z : Z.of_nat C=cutZ r.
Proof. pose proof V as W. unfold lin3x03_mid.cutDate,cutZ. clear - W. lia. Qed.
Lemma start_z : Z.of_nat C=startZ r.
Proof. pose proof cut_z as W. unfold startZ. rewrite (proj2 step_ok). clear - W. lia. Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3w48_c_y01g_num.turn_ok _ _ (proj1 roots))). Qed.
Lemma end_z : Z.of_nat (S QL)=endZ r.
Proof. pose proof last_z as W. unfold endZ. rewrite (proj1 step_ok). clear - W. lia. Qed.
Lemma room_s : C<QL /\ forall Q,Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. exact (lin3w48_c_y01g_num.room_ok N C (startZ r) (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z (proj1 (proj2 roots))). Qed.
Lemma zero_q : (lin3e573_order.valueAt (d0 N) (r0 N) QL 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof. exact (lin3w48_c_y01g_num.zero_ok ka QL (lQ r) ka7 last_z (proj1 (proj2 (proj2 roots)))). Qed.
Lemma pk64 : (64<=lin3e83_law.pK ka)%Z.
Proof. pose proof (proj1 (lin3e707_token.large_scale ka ltac:(pose proof ka7;lia))) as A. change (lin3e83_law.pK ka) with (Z.of_nat (P0K ka)). lia. Qed.
Lemma q_pos : (1<=lQ r)%Z.
Proof. rewrite <-last_z. pose proof (proj1 room_s) as A. clear - A. lia. Qed.
Lemma toll_t : (lin3e227_upper.tollL (upperP ka)<=lin3e573_order.valueAt (d0 N) (r0 N) (S QL) 0)%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 roots)))) as H.
 apply (lin3y03_num.ge_ok ka (lQ r) ka7 q_pos) in H;[|vm_compute;discriminate|vm_compute;discriminate].
 rewrite <-last_z,Nat2Z.id in H. unfold tollZA,tollZC in H.
 exact (lin3xb4_cap.toll_zeroL ka QL ka7 pk64 H).
Qed.
Lemma gone_t : lin3e659_bound.wideMarker (d0 N) (r0 N) (S QL)=0.
Proof. exact (lin3xb4_cap.marker_zeroL ka QL ka7 toll_t). Qed.
Lemma fee_t : (lin3e573_order.valueAt (d0 N) (r0 N) (S QL) 0-lin3e227_upper.tollL (upperP ka)<=64*p4 (upperP ka))%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 roots))))) as H.
 apply (lin3y03_num.lt_ok ka (lQ r) ka7 q_pos) in H;[|vm_compute;discriminate|vm_compute;discriminate].
 rewrite <-last_z,Nat2Z.id in H.
 exact (lin3xb4_cap.fee_capL ka QL ka7 pk64 ltac:(clear - H;lia)).
Qed.
Lemma ordinary_t : lT r<=3 /\ lin3x07_site.rootDatesV N C.
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 roots))))) as H. pose proof (proj1 room_s) as L. unfold lin3ex6u_level.rootT in H. rewrite (proj2 step_ok) in H.
 destruct (lin3x91_num.root_ok ka m (lM r) (lT r) ka7 V H) as (T0 & (L1 & L2) & L3).
 split;[exact T0|exact (conj L1 (conj L2 (conj L3 L)))].
Qed.
Lemma limit_c Q : Q<C -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. exact (proj1 (proj2 ordinary_t) Q). Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply limit_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsT ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (startZ r) (endZ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 parts)))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : C<S (S QL).
Proof. pose proof (proj1 room_s) as H. clear - H. lia. Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table C (S QL) start_z end_z.
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Definition orbit_t := lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
Definition shape_t := shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite count_all. reflexivity. Qed.
Lemma grow_t : rowsGrow all+rowGrow (d0 N) (r0 N) C (S QL)+(upperP ka+3)<=8*dP (lin3e584_row.profile ka (S (S z))).
Proof. exact (grow0 N _ m h2x q2 c _ _ C QL K ka_z Ch ltac:(pose proof (proj1 room_s);lia) Gz). Qed.
Definition rows_t f0 := rows_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti C (S QL) late Gz cap_t f0.
Lemma last_t f0 : List.last fs f0=(F1,3).
Proof. rewrite last_all. rewrite (front_ok N _ c _ _ _ D _ _ Qx table). reflexivity. Qed.
Lemma class_low : level (S (S (S z)))=z+7. Proof. unfold level. clear. lia. Qed.
Let M1 : 1000+4*ka<=m := proj1 (proj2 (proj2 (proj2 (proj1 class_ok)))).
Lemma low1 : level N<=16*m+43. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low2 : 2*(8*level N+64)<=4*m+11. Proof. pose proof K as A. pose proof M1 as B. clear - A B. lia. Qed.
Lemma low3 : (Z.of_nat z+17<=1073741824)%Z. Proof. pose proof cap_t as A. rewrite ka_z in A. clear - A. lia. Qed.
Lemma size_t : lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (S z) (lQ r) (endZ r) (startZ r)=true. Proof. exact (proj1 (proj2 (proj2 parts))). Qed.
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst).
Theorem core_zero s : level N=4*s+5 -> lin3x07_four.fourLift N -> Goal.
Proof.
 intros Ep Fo. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand). destruct step_ok as (ES & ER).
 destruct ordinary_t as (T0 & RD).
 assert (E2:endZ r=(lQ r+1)%Z) by (unfold endZ;rewrite ES;reflexivity).
 pose proof size_t as Si. rewrite E2,ES in Si. pose proof (lin3w48_c_y01g_num.lifts_size_ok N (S z) C (lQ r) (startZ r) last_z start_z Si) as Sf.
 exact (lin3exe_zline.line_from_lift_zero lowa lowb (S (S z)) z s m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 src dst0 class_low (proj1 (proj1 class_ok)) low3 Ep K
  Lf low1 low2 T0 RD (fun Q H=>proj2 room_s Q H) Fo zero_q gone_t toll_t fee_t Sf orbit_t shape_t count_t (rows_t (lin3x32_line.slotFront (lT r))) (last_t _) grow_t Start Run Out Hand).
Qed.
End Steps.
End Level.
Section Tables.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst).
Theorem zero_level : liftZero N r=true -> Goal.
Proof.
 intro H. unfold liftZero in H. apply lazy_and in H. destruct H as (B & T).
 assert (F:5<=N) by (pose proof T as T1;unfold zeroBase,classT in T1;repeat rewrite lazy_and in T1;apply Nat.leb_le;tauto).
 destruct (big N F) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (step_ok z r T) as (ES & _). unfold stopT in B. rewrite ES in B.
 destruct (lin3w48_c_y01g_num.lift_ok _ _ (proj1 (proj1 (proj2 (proj1 (class_ok z r T))))) (proj1 (roots z r T)) B) as (S1 & s & S2 & S3).
 exact (core_zero z r T src dst0 Start Run En s S2 S1).
Qed.
End Tables.
Definition liftZeroF (N:nat) (r:LineLevel) : bool :=
 stopT N r &&& (lin3exe_level.stepL r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsZ N r &&& lin3ex6u_fast.tableF N r).
Theorem zero_eq N r : liftZeroF N r=liftZero N r.
Proof. unfold liftZeroF,liftZero,zeroBase,lin3ex6u_fast.tableF,tableT. rewrite lin3ex6u_fast.rows_l. reflexivity. Qed.
