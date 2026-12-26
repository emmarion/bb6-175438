From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e565_seed lin3e573_order lin3e584_row lin3e83_law lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ex6u_s_four lin3ex6u_s_lean lin3ex6u_s_lift lin3ex6u_s_pass lin3ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3v19_floor lin3v20_lfour lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3w10_line lin3w48_c_x12_line lin3w48_c_x21_safe lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x03_ltwo lin3x03_mid lin3x03_tape lin3x07_cross lin3x07_four lin3x07_lend lin3x07_short lin3x07_site lin3x08_ready lin3x10_leanroot lin3x12_guard lin3x21_open lin3x28_full lin3x31_empty lin3x31_guard lin3x31_line lin3x32_frame lin3x32_line lin3x32_one lin3x38_three lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap.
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
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Inductive rootKind := Ordinary | Lean | Empty.
Inductive stopKind := CrossOne | CrossTwo | CrossFour | MergeShort | MergeFull | MergeLift | CrossThree | OtherPass.
Record LineLevel := { lR : rootKind; lS : stopKind; lM : Z; lT : nat; lQ : Z; lU : Z; lCut : list Z }.
Definition idx (d:Z) : Z := ((d-9)/4)%Z.
Definition quo (d:Z) : Z := ((d-9) mod 4)%Z.
Fixpoint tiesZ (a:nat) (d:Z) : list Z := match a with O => [] | S b => idx d::tiesZ b (idx d) end.
Definition datesZ (M:nat) (l:list Z) : list Z := l++tiesZ (S M-length l) (List.last l 0%Z).
Definition hzOf (D:list Z) (j:nat) : Z := idx (List.nth j D 9%Z).
Definition qzOf (D:list Z) (j:nat) : Z := quo (List.nth j D 9%Z).
Definition HfOf (D:list Z) (j:nat) : nat := Z.to_nat (hzOf D j).
Definition qfOf (D:list Z) (j:nat) : nat := Z.to_nat (qzOf D j).
Definition tz (D:list Z) (j:nat) : Z := (9+4*hzOf D j+qzOf D j)%Z.
Definition mz (hx:Z) (D:list Z) (j:nat) : Z := match j with O => hx | S i => hzOf D i end.
Section Tests.
Local Open Scope Z_scope.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition cutT (i:nat) (u mu:Z) : bool :=
 (4<=?u) &&& lin3w48_c_y01g_fast.highLZ ka i u (u/2) X &&& lin3w48_c_y01g_fast.highLZ ka i u (u/2-2) X &&& lin3w48_c_y01g_fast.zeroLZ ka i mu X.
Definition numsT : bool :=
 lin3w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& lin3w48_c_y01g_fast.tightLZ ka 1 (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 cutT 0 (9+4*hx+qx) m &&& allZ (fun j=>cutT (S j) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)).
Definition chainT : bool :=
 (9+4*hx+qx<?m) &&& (tz D 0<?hx) &&& allZ (fun j=>tz D (S j)<=?hzOf D j) (List.seq 0 M) &&&
 allZ (fun j=>tz D (S j)<?hzOf D j) (List.seq 0 c) &&& Nat.ltb c M.
Definition sizesT : bool :=
 (8*Z.of_nat ka+400<=?hx) &&& allZ (fun j=>8*Z.of_nat ka+400<=?hzOf D j) (List.seq 0 (S c)) &&& allZ (fun j=>0<=?hzOf D j) (List.seq 0 (S M)).
Definition tiesT : bool :=
 allZ (fun j=>hzOf D j=?tz D (S j)) (List.seq c (M-c)) &&& (hzOf D M=?10) &&& (13*4^Z.of_nat (M-c)-3<?hzOf D c).
Definition growT (C Q:Z) : bool :=
 growB C (Q+1) (8*X+16)+(growB (9+4*hx+qx) (m+1) (sizeZ X 0)+growS X (tz D) (mz hx D) 0 (S M))<=?8*sizeZ X (S (S M)).
Definition frontT : bool := match lastF c (qfOf D) 0 (S M) (lin3x12_guard.cutFront (Z.to_nat qx)) with lin3f27_link.F1 => true | _ => false end.
Definition rowsT (C Q:Z) : bool := chainT &&& sizesT &&& tiesT &&& growT C Q &&& frontT &&& numsT.
End Tests.
Definition indexC (r:LineLevel) : nat := length (lCut r)-1.
Definition cutZ (r:LineLevel) : Z := (4*lM r+12+Z.of_nat (lT r))%Z.
Definition startZ (r:LineLevel) : Z := (cutZ r+match lR r with Ordinary => 0 | _ => 1 end)%Z.
Definition endZ (r:LineLevel) : Z := (lQ r+match lS r with MergeLift => 1 | _ => 0 end)%Z.
Definition slotE (s:stopKind) : Z := match s with CrossFour => 1 | MergeLift => 2 | _ => 0 end%Z.
Definition classT (N:nat) (r:LineLevel) : bool := Nat.leb 5 N &&& lin3x21_open.openTest (level N) &&& (Z.of_nat (level N)<=?1072000000)%Z &&& Nat.eqb (level N mod 4) 1 &&& (1000+4*Z.of_nat (level N)<=?lM r)%Z.
Definition rootT (N:nat) (r:LineLevel) : bool :=
 match lR r,lT r with
 | Ordinary,_ => lin3w48_c_y01g_num.rootT (level N) (lM r) (lT r)
 | Lean,O => lin3w48_c_y01g_num.seedT (level N) &&& lin3w48_c_y01g_num.leanT (level N) (2*lM r+5)
 | Empty,O => lin3w48_c_y01g_num.seedT (level N) &&& lin3w48_c_y01g_num.emptyT (level N) (2*lM r+5)
 | Empty,2 => lin3w48_c_y01g_num.seedT (level N) &&& lin3w48_c_y01g_num.emptyT (level N) (2*lM r+6)
 | _,_ => false end.
Definition rootsT (N:nat) (r:LineLevel) : bool :=
 lin3w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (startZ r) (lQ r) &&& lin3w48_c_y01g_num.zeroT0 (level N) (endZ r) &&& rootT N r.
Definition stepT (r:LineLevel) : bool := match lS r with CrossFour => match lR r with Ordinary => true | _ => false end
 | MergeLift => match lR r,lT r with Ordinary,2 => true | _,_ => false end | _ => true end.
Definition stopT (N:nat) (r:LineLevel) : bool := match lS r with
 | CrossOne => lin3w48_c_y01g_num.oneT (level N) (lQ r) | CrossTwo => lin3w48_c_y01g_num.twoT (level N) (lQ r) | CrossFour => lin3w48_c_y01g_num.fourT (level N) (lQ r)
 | MergeShort => lin3w48_c_y01g_num.shortT (level N) (lQ r) | MergeFull => lin3w48_c_y01g_num.fullT (level N) (lQ r) | MergeLift => lin3w48_c_y01g_num.liftT (level N) (lQ r) | CrossThree => lin3w48_c_y01h_three.threeT (level N) (lQ r) | OtherPass => false end.
Definition tableT (N:nat) (r:LineLevel) : bool :=
 rowsT (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r).
Definition baseT (N:nat) (r:LineLevel) : bool :=
 stepT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsT N r &&& tableT N r.
Definition lineT (N:nat) (r:LineLevel) : bool := stopT N r &&& baseT N r.
Lemma all_seq f a b : allZ f (List.seq a b)=true -> forall j,a<=j<a+b -> f j=true.
Proof. intros H j J. apply (all_ok f _ H). apply List.in_seq. exact J. Qed.
Lemma quo_range d : (0<=quo d<=3)%Z.
Proof. unfold quo. pose proof (Z.mod_pos_bound (d-9) 4 eq_refl) as B. clear - B. lia. Qed.
Section Meaning.
Variables (n M c m:nat) (mZ hx qx:Z) (D:list Z) (C Q:Z).
Local Notation ka := (level n).
Local Notation X := (lin3w48_c_y01g_num.scaleZ (level n)).
Local Notation h2x := (Z.to_nat hx).
Local Notation q2 := (Z.to_nat qx).
Local Notation Hf := (HfOf D).
Local Notation qf := (qfOf D).
Hypothesis K7 : 7<=ka.
Hypothesis EM : Z.of_nat m=mZ.
Hypothesis Qx : (0<=qx<=3)%Z.
Hypothesis T : rowsT ka M c X mZ hx qx D C Q=true.
Lemma parts : numsT ka M c X mZ hx qx D=true /\ chainT M c mZ hx qx D=true /\ sizesT ka M c hx D=true /\ tiesT M c D=true /\ growT M X mZ hx qx D C Q=true /\ frontT M c qx D=true.
Proof. pose proof T as H. unfold rowsT in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma hx_z : Z.of_nat h2x=hx.
Proof. destruct parts as (_ & _ & S & _). unfold sizesT in S. repeat rewrite lazy_and in S. destruct S as ((A & _) & _). apply Z.leb_le in A. apply Z2Nat.id. clear - A. lia. Qed.
Lemma qx_z : Z.of_nat q2=qx. Proof. apply Z2Nat.id. exact (proj1 Qx). Qed.
Lemma hf_z j : j<=M -> Z.of_nat (Hf j)=hzOf D j.
Proof.
 intro J. destruct parts as (_ & _ & S & _). unfold sizesT in S. repeat rewrite lazy_and in S. destruct S as (_ & A).
 pose proof (all_seq _ _ _ A j ltac:(clear - J;lia)) as B. apply Z.leb_le in B. apply Z2Nat.id. exact B.
Qed.
Lemma qf_z j : Z.of_nat (qf j)=qzOf D j. Proof. apply Z2Nat.id. exact (proj1 (quo_range _)). Qed.
Lemma qf_le j : qf j<=3.
Proof. pose proof (qf_z j) as E. pose proof (proj2 (quo_range (List.nth j D 9%Z))) as L. unfold qzOf in E. clear - E L. lia. Qed.
Lemma dt_z j : j<=M -> Z.of_nat (dt Hf qf j)=tz D j.
Proof. intro J. unfold lin3ex6u_y01h_rows.dt,lin3e565_seed.thirdDate,tz. rewrite <-(hf_z j J),<-(qf_z j). clear. lia. Qed.
Lemma dt2_z : Z.of_nat (dt2 h2x q2)=(9+4*hx+qx)%Z.
Proof. pose proof hx_z as A. pose proof qx_z as B. unfold lin3ex6u_y01h_rows.dt2,lin3e565_seed.thirdDate. clear - A B. lia. Qed.
Lemma mf_z j : j<=S M -> Z.of_nat (Mf h2x Hf j)=mz hx D j.
Proof. intro J. destruct j as [|i];[exact hx_z|exact (hf_z i ltac:(clear - J;lia))]. Qed.
Theorem chain_ok : lin3ex6u_y01h_rows.rowChain M m h2x q2 c Hf qf.
Proof.
 pose proof (proj1 (proj2 parts)) as H. unfold chainT in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 apply Z.ltb_lt in A,B. apply Nat.ltb_lt in G. split;[|split;[|split;[|split]]].
 - pose proof dt2_z as W. clear - A W EM. lia.
 - pose proof (dt_z 0 (Nat.le_0_l _)) as W. pose proof hx_z as V. clear - B W V. lia.
 - intros j J. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. apply Z.leb_le in L.
   pose proof (dt_z (S j) J) as W. pose proof (hf_z j ltac:(clear - J;lia)) as V. clear - L W V. lia.
 - intros j J. pose proof (all_seq _ _ _ F j ltac:(clear - J;lia)) as L. apply Z.ltb_lt in L.
   pose proof (dt_z (S j) ltac:(clear - J G;lia)) as W. pose proof (hf_z j ltac:(clear - J G;lia)) as V. clear - L W V. lia.
 - exact G.
Qed.
Lemma c_lt : c<M. Proof. exact (proj2 (proj2 (proj2 (proj2 chain_ok)))). Qed.
Theorem sizes_ok : lin3ex6u_y01h_orbit.rowSizes ka h2x q2 c Hf qf.
Proof.
 pose proof (proj1 (proj2 (proj2 parts))) as H. unfold sizesT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & _).
 apply Z.leb_le in A. pose proof c_lt as CM. split;[|split;[exact qf_le|split]].
 - pose proof qx_z as E. clear - E Qx. lia.
 - pose proof hx_z as E. clear - E A. lia.
 - intros j J. pose proof (all_seq _ _ _ B j ltac:(clear - J;lia)) as L. apply Z.leb_le in L. pose proof (hf_z j ltac:(clear - J CM;lia)) as V. clear - L V. lia.
Qed.
Theorem ties_ok : lin3ex6u_y01h_orbit.rowTies M c Hf qf.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts)))) as H. unfold tiesT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & E).
 apply Z.eqb_eq in B. apply Z.ltb_lt in E. pose proof c_lt as CM. split;[|split].
 - intros j J. pose proof (all_seq _ _ _ A j ltac:(clear - J CM;lia)) as L. apply Z.eqb_eq in L.
   pose proof (dt_z (S j) ltac:(clear - J;lia)) as W. pose proof (hf_z j ltac:(clear - J;lia)) as V. clear - L W V. lia.
 - pose proof (hf_z M (le_n _)) as V. clear - B V. lia.
 - pose proof (hf_z c (Nat.lt_le_incl _ _ CM)) as V. assert (P:Z.of_nat (4^(M-c))=(4^Z.of_nat (M-c))%Z) by (rewrite Nat2Z.inj_pow;reflexivity).
   pose proof (Nat.pow_nonzero 4 (M-c) ltac:(discriminate)) as Q0. revert E V P Q0. generalize (4^(M-c)) (4^Z.of_nat (M-c))%Z. clear. intros. lia.
Qed.
Lemma cut_ok i u uz mu muz : Z.of_nat u=uz -> Z.of_nat mu=muz -> cutT ka X i uz muz=true -> lin3ex6u_y01h_rows.cutNum ka i u mu.
Proof.
 intros <- <- H. unfold cutT in H. repeat rewrite lazy_and in H. destruct H as (((A & B) & E) & F). apply Z.leb_le in A.
 assert (E1:Z.of_nat (u/2)=(Z.of_nat u/2)%Z) by exact (Nat2Z.inj_div u 2).
 assert (L:2<=u/2) by (apply Nat.div_le_lower_bound;[discriminate|clear - A;lia]).
 assert (E2:Z.of_nat (u/2-2)=(Z.of_nat u/2-2)%Z) by (rewrite <-E1;clear - L;lia).
 pose proof (Nat.div_le_upper_bound u 2 u ltac:(discriminate) ltac:(clear;lia)) as I.
 pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. split;[|split].
 - rewrite lin3w48_c_y01g_fast.high_eq in B. exact (lin3w48_c_x12_line.high_testL ka i u (u/2) _ _ _ K7 P eq_refl E1 I B).
 - rewrite lin3w48_c_y01g_fast.high_eq in E. exact (lin3w48_c_x12_line.high_testL ka i u (u/2-2) _ _ _ K7 P eq_refl E2 (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) I) E).
 - rewrite lin3w48_c_y01g_fast.zero_eq in F. exact (lin3w48_c_x12_line.zero_testL ka i mu _ _ K7 P eq_refl F).
Qed.
Theorem nums_ok : lin3ex6u_y01h_rows.rowNums ka M m h2x q2 c Hf qf.
Proof.
 pose proof (proj1 parts) as H. unfold numsT in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 rewrite lin3w48_c_y01g_fast.tight_eq in A,B. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. pose proof hx_z as Hx. pose proof qx_z as Q2. pose proof c_lt as CM. pose proof sizes_ok as (_ & _ & _ & Sz).
 split;[|split;[|split;[|split]]].
 - apply (lin3w48_c_x21_safe.tight_testL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x) _ _ _ K7 P) in A;[exact A|unfold lin3ex6u_y01h_rows.U2|unfold lin3ex6u_y01h_rows.K2|unfold lin3ex6u_y01h_rows.U2,lin3ex6u_y01h_rows.K2];clear - Hx Q2;lia.
 - pose proof (hf_z 0 (Nat.le_0_l _)) as V. pose proof (qf_z 0) as W.
   apply (lin3w48_c_x21_safe.tight_testL ka 1 (lin3ex6u_y01h_rows.Uf Hf qf 0) (lin3ex6u_y01h_rows.Kf Hf 0) _ _ _ K7 P) in B;[exact B|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - intros j J. pose proof (hf_z (S j) J) as V. pose proof (qf_z (S j)) as W. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. cbv beta in L. rewrite lin3w48_c_y01g_fast.corn_eq in L.
   apply (lin3w48_c_x12_line.corn_testL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf (S j)) (lin3ex6u_y01h_rows.Kf Hf (S j)) _ _ _ K7 P) in L;[exact L|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - exact (cut_ok 0 _ _ _ _ dt2_z EM F).
 - intros j J. pose proof (all_seq _ _ _ G j ltac:(clear - J;lia)) as L.
   refine (cut_ok (S j) _ _ _ _ (dt_z j ltac:(clear - J CM;lia)) _ L). rewrite <-(mf_z j ltac:(clear - J CM;lia)).
   assert (1<=Mf h2x Hf j);[|clear - H;lia]. destruct j as [|i];[pose proof sizes_ok as (_ & _ & S1 & _);cbn [lin3ex6u_y01h_rows.Mf];clear - S1;lia|].
   specialize (Sz i ltac:(clear - J;lia)). cbn [lin3ex6u_y01h_rows.Mf]. clear - Sz. lia.
Qed.
Lemma grow_ext P du dm ev fm a : forall i,(forall j,i<=j<i+a -> du j=ev j /\ dm j=fm j) -> growS P du dm i a=growS P ev fm i a.
Proof.
 induction a as [|a IH];intros i E;[reflexivity|]. cbn [growS]. destruct (E i ltac:(clear;lia)) as (-> & ->).
 rewrite (IH (S i));[reflexivity|]. intros j J. apply E. clear - J. lia.
Qed.
Theorem growth_ok CR QL : Z.of_nat CR=C -> Z.of_nat QL=Q ->
 growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QL) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mf h2x Hf j)).
Proof.
 intros EC EQ. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 parts))))) as H. unfold growT in H. apply Z.leb_le in H.
 unfold growthZ. change (Z.of_nat (P0K ka)) with (lin3e83_law.pK ka). rewrite (lin3w48_c_y01g_num.scale_ok ka),EC,EQ,EM,dt2_z.
 rewrite (grow_ext X _ _ (tz D) (mz hx D) (S M) 0);[exact H|]. intros j J. split;[apply dt_z|apply mf_z];clear - J;lia.
Qed.
Theorem front_ok : lastF c qf 0 (S M) (lin3x12_guard.cutFront q2)=F1.
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts))))) as H. unfold frontT in H.
 destruct (lastF c (qfOf D) 0 (S M) (lin3x12_guard.cutFront q2));solve[reflexivity|discriminate H].
Qed.
End Meaning.
Theorem line_from_pass_empty lowa lowb n0 z m t0 wd hh rc cb lc lt qs hc P g ws all fs bb fr0 qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let C:=lin3x03_mid.cutDate m t0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=C -> t0=0 \/ t0=2 ->
 lin3x31_empty.emptyRootAt (S n) m t0 -> (forall Q,Q<C -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3x07_site.passF (S n) (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) fr0 qe -> qeShort (S n)<=qe<=qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x31_line.sizesFull (S n) (S z) (S C) ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP (S k))) (emptyFront t0,3) all fs -> List.last fs (emptyFront t0,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) (S C) (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL C Ek Z1 Zc K4 K17 Lf HD Big T0 Em Room Pa Near Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K41:level (S n) mod 4=1).
 { change (level (S n)) with (S k). pose proof (Nat.div_mod_eq k 4) as E. rewrite K4,Nat.add_0_r in E. rewrite E.
   replace (S (4*(k/4))) with (1+k/4*4) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. }
 pose proof (lin3x31_empty.empty_ready (S n) m t0 K7 T0 Em) as Rd. fold C in Rd.
 pose proof (lin3x31_empty.root_empty (S n) m t0 K7 HD T0 Em Room) as Rp. fold C in Rp.
 pose proof (lin3x08_ready.stop_passR (S n) (S C) (lin3x31_empty.emptyRow (S n) m t0) _ _ _ K7 Rd Pa) as St.
 assert (Sl:lin3i42_link.botOKG (dP (d0 (S n))) (FE,3) (lin3x31_empty.emptyRow (S n) m t0) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow (S n) m t0)=(emptyFront t0,3)).
 { destruct T0 as [E|E];rewrite E in *;[exact (lin3x31_guard.empty_slot0 (S n) m K7 Em)|exact (lin3x31_guard.empty_slot2 (S n) m K7 Em)]. }
 assert (Nf:lin3x03_tape.settle fr0<>FV) by (destruct fr0;discriminate).
 pose proof Em as (Lim & Over & Er & Late). fold C in Lim,Over,Er,Late.
 refine (lin3ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m (S C) (lin3x31_empty.emptyRow (S n) m t0) wd (S QL) _ _
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb Rp St _ Start Run Out).
 refine (lin3x31_line.line_rows_full (S n) (S z) (S C) _ _ all K1 Sz Gr Near _ _ fs (emptyFront t0,3) bb Nf Sh Len (proj2 Sl) Free Last _).
 destruct (lin3x31_line.root_window (S n) (S z) (S C) _ all K1 Sz Gr Near) as (Lo & Hi).
 exact (lin3x31_guard.empty_guard (S n) C QL _ K7 Rd Er (Nat.lt_le_incl _ _ Late) Zero Big (proj1 Sl) _ _ _ Nf Lo Hi).
Qed.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : baseT N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts5 : stepT r=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (S z) (lQ r) (endZ r) (startZ r)=true /\ rootsT N r=true /\ tableT N r=true.
Proof. pose proof T as H. unfold baseT in H. repeat rewrite lazy_and in H. tauto. Qed.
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
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3w48_c_y01g_num.turn_ok _ _ turn_t)). Qed.
Lemma end_z : Z.of_nat endN=endZ r.
Proof. pose proof last_z as W. unfold endN,endZ. destruct (lS r);clear - W;lia. Qed.
Lemma room_s : startN<QL /\ forall Q,Q<startN -> lin3h05_origin.roomAtO true N Q.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT in H. repeat rewrite lazy_and in H. destruct H as (((_ & E) & _) & _).
 exact (lin3w48_c_y01g_num.room_ok N startN (startZ r) (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z E).
Qed.
Lemma cut_le : C<=startN. Proof. unfold startN. destruct (lR r);clear;lia. Qed.
Lemma room_c Q : Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). pose proof cut_le as A. clear - H A. lia. Qed.
Lemma zero_t : (lin3e573_order.valueAt (d0 N) (r0 N) endN 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT in H. repeat rewrite lazy_and in H. destruct H as ((_ & F) & _).
 exact (lin3w48_c_y01g_num.zero_ok ka endN (endZ r) ka7 end_z F).
Qed.
Lemma root_t : rootT N r=true.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsT in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma even0 : 2*S (2*m+5)=lin3x03_mid.cutDate m 0. Proof. unfold lin3x03_mid.cutDate. clear. lia. Qed.
Lemma even2 : 2*S (2*m+6)=lin3x03_mid.cutDate m 2. Proof. unfold lin3x03_mid.cutDate. clear. lia. Qed.
Lemma ordinary_t : lR r=Ordinary -> lT r<=3 /\ lin3x07_site.rootDatesV N C.
Proof.
 intro E. pose proof root_t as H. pose proof (proj1 room_s) as L. unfold rootT,startN in *. rewrite E in H,L.
 destruct (lin3w48_c_y01g_num.root_ok ka m (lM r) (lT r) ka7 V H) as (T0 & (L1 & L2) & L3).
 split;[exact T0|exact (conj L1 (conj L2 (conj L3 L)))].
Qed.
Lemma lean_t : lR r=Lean -> lT r=0 /\ lin3x10_leanroot.leanRootAt N m /\
 (8*4^Z.of_nat (upperP ka)<lin3e573_order.valueAt (d0 N) (r0 N) (4*m+12) (lin3e259_index.markerAt 2 (4*m+12))<=9*4^Z.of_nat (upperP ka))%Z.
Proof.
 intro E. pose proof root_t as H. pose proof (proj1 room_s) as L. unfold rootT,startN in *. rewrite E in H,L. destruct (lT r) as [|x];[|discriminate H]. split;[reflexivity|].
 apply lazy_and in H. destruct H as (Se & H).
 destruct (lin3w48_c_y01g_num.lean_ok ka (2*m+5) (2*lM r+5)%Z ka7 ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le & Ba).
 assert (E0:2*S (2*m+5)=4*m+12) by (clear;lia). rewrite E0 in Li,Ov,Le,Ba. unfold lin3x03_mid.cutDate in L.
 split;[|exact Ba]. split;[exact Li|]. split;[exact Ov|]. split;[exact Le|]. clear - L. lia.
Qed.
Lemma empty_t : lR r=Empty -> (lT r=0 \/ lT r=2) /\ lin3x31_empty.emptyRootAt N m (lT r).
Proof.
 intro E. pose proof root_t as H. pose proof (proj1 room_s) as L. unfold rootT,startN in *. rewrite E in H,L.
 destruct (lT r) as [|[|[|x]]];try discriminate H;apply lazy_and in H;destruct H as (Se & H).
 - split;[left;reflexivity|].
   destruct (lin3w48_c_y01g_num.empty_ok ka (2*m+5) (2*lM r+5)%Z ka7 ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le). rewrite even0 in Li,Ov,Le.
   exact (conj Li (conj Ov (conj Le L))).
 - split;[right;reflexivity|].
   destruct (lin3w48_c_y01g_num.empty_ok ka (2*m+6) (2*lM r+6)%Z ka7 ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le). rewrite even2 in Li,Ov,Le.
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
Lemma table : rowsT ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (startZ r) (endZ r)=true.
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
Definition orbit_t := lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti.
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
Lemma five N r : baseT N r=true -> 5<=N.
Proof. intro T. unfold baseT,classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Lemma big N : 5<=N -> exists z,N=S (S (S (S z))). Proof. intro H. exists (N-4). clear - H. lia. Qed.
Lemma facts_n N r : baseT N r=true -> lin3w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Proof.
 intro T. destruct (big N (five N r T)) as (z & E). subst N. pose proof (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _). exact (conj (turn_t z r T) (conj K9 K41)).
Qed.
Lemma line_base N r : lineT N r=true -> baseT N r=true.
Proof. intro H. unfold lineT in H. apply lazy_and in H. exact (proj2 H). Qed.
Section Tables.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst).
Theorem line_pass fr0 qe : baseT N r=true -> lS r<>CrossFour -> lS r<>MergeLift ->
 lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 -> Goal.
Proof.
 intros T Nf Nl Pa Near. destruct (big N (five N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (core_pass z r T src dst0 Start Run En fr0 qe Nf Nl Pa Near).
Qed.
Theorem line_level : lineT N r=true -> Goal.
Proof.
 intro H. unfold lineT in H. apply lazy_and in H. destruct H as (B & T). destruct (facts_n N r T) as (Tu & K9 & K41).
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
