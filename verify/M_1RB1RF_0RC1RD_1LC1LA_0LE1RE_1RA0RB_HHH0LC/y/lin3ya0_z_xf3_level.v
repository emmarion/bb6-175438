(* lin3ya0_z_xf3_level: lin3xf3_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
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
From L3 Require Import lin3xf3_level.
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
Section TestsX.
Local Open Scope Z_scope.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition crossT (u mu:Z) : bool :=
 lin3ya0_z_w48_c_y01g_fast.highLZ ka 0 (u+1) ((u+1)/2) X &&& lin3ya0_z_w48_c_y01g_fast.highLZ ka 0 (u+1) ((u+1)/2-2) X &&& lin3ya0_z_xb7_cap.capGZ 3 ka 0 u (u/2) X &&&
 lin3ya0_z_w48_c_y01g_fast.zeroLZ ka 0 mu X &&& lin3ya0_z_w48_c_y01g_fast.highLZ ka 0 (mu+1) 0 X &&& lin3ya0_z_xb7_cap.capGZ 6 ka 0 (mu+1) 0 X.
Definition numsX : bool :=
 lin3ya0_z_w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& lin3ya0_z_w48_c_y01g_fast.tightLZ ka 1 (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 crossT (9+4*hx+qx) m &&& allZ (fun j=>cutT ka X (S j) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)).
Definition numsXF : bool :=
 let tb:=lin3ya0_z_w48_fast.table ka X (S (S M)) in let g:=lin3ya0_z_w48_fast.getE ka X tb in
 lin3ya0_z_ex6u_fast.tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& lin3ya0_z_ex6u_fast.tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ya0_z_ex6u_fast.cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 crossT (9+4*hx+qx) m &&& allZ (fun j=>lin3ya0_z_ex6u_fast.cutF X (g (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)).
Theorem nums_x : numsXF=numsX.
Proof.
 unfold numsXF,numsX. cbv zeta. rewrite !lin3ya0_z_w48_fast.get_eq,!lin3ya0_z_ex6u_fast.tight_l.
 rewrite (lin3ex6u_fast.all_l (fun j=>lin3ya0_z_ex6u_fast.cornE (S j) (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)
  (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)) by (intro j;rewrite !lin3ya0_z_w48_fast.get_eq;apply lin3ya0_z_ex6u_fast.corn_l).
 rewrite (lin3ex6u_fast.all_l (fun j=>lin3ya0_z_ex6u_fast.cutF X (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (tz D j) (mz hx D j-1)) (fun j=>cutT ka X (S j) (tz D j) (mz hx D j-1))) by (intro j;rewrite lin3ya0_z_w48_fast.get_eq;apply lin3ya0_z_ex6u_fast.cut_l).
 reflexivity.
Qed.
Definition growX (C Q:Z) : bool :=
 growB C (Q+1) (8*X+16)+(growB (9+4*hx+qx+1) (m+2) (sizeZ X 0)+growS X (tz D) (mz hx D) 0 (S M))<=?8*sizeZ X (S (S M)).
Definition frontX : bool := match lastF c (qfOf D) 0 (S M) lin3f27_link.FV with lin3f27_link.F1 => true | _ => false end.
Definition rowsX (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growX C Q &&& frontX &&& numsX.
Definition rowsXF (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growX C Q &&& frontX &&& numsXF.
Lemma rows_x C Q : rowsXF C Q=rowsX C Q. Proof. unfold rowsXF,rowsX. rewrite nums_x. reflexivity. Qed.
End TestsX.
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
Hypothesis T : rowsX ka M c X mZ hx qx D C Q=true.
Lemma parts : numsX ka M c X mZ hx qx D=true /\ chainT M c mZ hx qx D=true /\ sizesT ka M c hx D=true /\ tiesT M c D=true /\ growX M X mZ hx qx D C Q=true /\ frontX M c D=true.
Proof. pose proof T as H. unfold rowsX in H. repeat rewrite lazy_and in H. tauto. Qed.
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
 - rewrite lin3ya0_z_w48_c_y01g_fast.high_eq in B. exact (lin3ya0_z_w48_c_x12_line.high_testL ka i u (u/2) _ _ _ K7 P eq_refl E1 I B).
 - rewrite lin3ya0_z_w48_c_y01g_fast.high_eq in E. exact (lin3ya0_z_w48_c_x12_line.high_testL ka i u (u/2-2) _ _ _ K7 P eq_refl E2 (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) I) E).
 - rewrite lin3ya0_z_w48_c_y01g_fast.zero_eq in F. exact (lin3ya0_z_w48_c_x12_line.zero_testL ka i mu _ _ K7 P eq_refl F).
Qed.
Lemma cross_ok u uz mu muz : Z.of_nat u=uz -> Z.of_nat mu=muz -> crossT ka X uz muz=true -> (3<=u)%nat -> lin3xf3_rows.crossNum ka u mu.
Proof.
 intros <- <- H BIG. unfold crossT in H. repeat rewrite lazy_and in H. destruct H as (((((A & B) & E) & F) & G) & I0).
 pose proof (lin3w48_c_y01g_num.scale_ok ka) as P.
 assert (Eu:Z.of_nat (S u)=(Z.of_nat u+1)%Z) by (clear;lia). assert (Em:Z.of_nat (S mu)=(Z.of_nat mu+1)%Z) by (clear;lia).
 assert (E1:Z.of_nat (S u/2)=((Z.of_nat u+1)/2)%Z) by (rewrite <-Eu;exact (Nat2Z.inj_div (S u) 2)).
 assert (E0:Z.of_nat (u/2)=(Z.of_nat u/2)%Z) by exact (Nat2Z.inj_div u 2).
 pose proof (Nat.div_le_upper_bound (S u) 2 (S u) ltac:(discriminate) ltac:(clear;lia)) as I1. pose proof (Nat.div_le_upper_bound u 2 u ltac:(discriminate) ltac:(clear;lia)) as I2.
 rewrite lin3ya0_z_w48_c_y01g_fast.high_eq in A,B,G. rewrite lin3ya0_z_w48_c_y01g_fast.zero_eq in F.
 split;[|split;[|split;[|split;[|split]]]].
 - exact (lin3ya0_z_w48_c_x12_line.high_testL ka 0 _ _ _ _ _ K7 P Eu E1 I1 A).
 - destruct (Nat.le_gt_cases 2 (S u/2)) as [L|L].
   + refine (lin3ya0_z_w48_c_x12_line.high_testL ka 0 (S u) (S u/2-2) _ _ _ K7 P Eu _ (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) I1) B). rewrite <-E1. clear - L. lia.
   + exfalso. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ L (Nat.div_le_lower_bound (S u) 2 2 ltac:(discriminate) ltac:(clear - BIG;lia)))).
 - exact (lin3ya0_z_xb7_cap.cap_testL 3 3 ka 0 _ _ _ _ _ K7 P eq_refl E0 I2 eq_refl E).
 - exact (lin3ya0_z_w48_c_x12_line.zero_testL ka 0 mu _ _ K7 P eq_refl F).
 - exact (lin3ya0_z_w48_c_x12_line.high_testL ka 0 _ _ _ _ _ K7 P Em eq_refl (Nat.le_0_l _) G).
 - exact (lin3ya0_z_xb7_cap.cap_testL 6 6 ka 0 _ _ _ _ _ K7 P Em eq_refl (Nat.le_0_l _) eq_refl I0).
Qed.
Theorem nums_ok : lin3xf3_rows.rowNums ka M m h2x q2 c Hf qf.
Proof.
 pose proof (proj1 parts) as H. unfold numsX in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 rewrite lin3ya0_z_w48_c_y01g_fast.tight_eq in A,B. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. pose proof hx_z as Hx. pose proof qx_z as Q2. pose proof c_lt as CM. pose proof sizes_ok as (_ & _ & _ & Sz).
 split;[|split;[|split;[|split]]].
 - apply (lin3ya0_z_w48_c_x21_safe.tight_testL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x) _ _ _ K7 P) in A;[exact A|unfold lin3ex6u_y01h_rows.U2|unfold lin3ex6u_y01h_rows.K2|unfold lin3ex6u_y01h_rows.U2,lin3ex6u_y01h_rows.K2];clear - Hx Q2;lia.
 - pose proof (hf_z 0 (Nat.le_0_l _)) as V. pose proof (qf_z 0) as W.
   apply (lin3ya0_z_w48_c_x21_safe.tight_testL ka 1 (lin3ex6u_y01h_rows.Uf Hf qf 0) (lin3ex6u_y01h_rows.Kf Hf 0) _ _ _ K7 P) in B;[exact B|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - intros j J. pose proof (hf_z (S j) J) as V. pose proof (qf_z (S j)) as W. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. cbv beta in L. rewrite lin3ya0_z_w48_c_y01g_fast.corn_eq in L.
   apply (lin3ya0_z_w48_c_x12_line.corn_testL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf (S j)) (lin3ex6u_y01h_rows.Kf Hf (S j)) _ _ _ K7 P) in L;[exact L|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - exact (cross_ok _ _ _ _ dt2_z EM F ltac:(unfold lin3ex6u_y01h_rows.dt2,lin3e565_seed.thirdDate;clear;lia)).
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
 lin3xf3_free.growthX (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QL) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mf h2x Hf j)).
Proof.
 intros EC EQ. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 parts))))) as H. unfold growX in H. apply Z.leb_le in H.
 unfold lin3xf3_free.growthX. change (Z.of_nat (P0K ka)) with (lin3e83_law.pK ka). rewrite (lin3w48_c_y01g_num.scale_ok ka),EC,EQ,EM,dt2_z.
 rewrite (grow_ext X _ _ (tz D) (mz hx D) (S M) 0);[exact H|]. intros j J. split;[apply dt_z|apply mf_z];clear - J;lia.
Qed.
Theorem front_ok : lastF c qf 0 (S M) lin3f27_link.FV=F1.
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts))))) as H. unfold frontX in H.
 destruct (lastF c (qfOf D) 0 (S M) lin3f27_link.FV);solve[reflexivity|discriminate H].
Qed.
End Meaning.
Section Defs.
Local Open Scope Z_scope.
Definition rootsX (N:nat) (r:LineLevel) : bool :=
 lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutZ r+1) (lQ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r) &&& lin3ya0_z_xf3_num.occ3T (level N) (2*lM r+7).
Definition tableX (N:nat) (r:LineLevel) : bool :=
 rowsX (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition tableXF (N:nat) (r:LineLevel) : bool :=
 rowsXF (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (cutZ r+1) (lQ r).
Definition baseX (N:nat) (r:LineLevel) : bool :=
 lastT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&& rootsX N r &&& tableX N r.
Definition crossLine (N:nat) (r:LineLevel) : bool := lin3ya0_z_w48_c_y01g_num.twoT (level N) (lQ r) &&& baseX N r.
Definition crossLineF (N:nat) (r:LineLevel) : bool := lin3ya0_z_w48_c_y01g_num.twoT (level N) (lQ r) &&&
 (lastT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&& rootsX N r &&& tableXF N r).
Theorem cross_eq N r : crossLineF N r=crossLine N r. Proof. unfold crossLineF,crossLine,baseX,tableXF,tableX. rewrite rows_x. reflexivity. Qed.
End Defs.
Section RowsK.
Variables (n z CR qe:nat) (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Local Notation d0k := (lin3e257_measured.lowD (level n) 3).
Local Notation r0k := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation up := (upperP (level n)).
Theorem line_rows_link fr (Rows:list lin3f27_fold.rowD->Prop) bb : level n=z+7 -> lin3xs6_z_x31_line.sizesFull n z CR ->
 rowsGrow ws+rowGrow d0k r0k CR (S QL)<=8*dP (lin3e584_row.profile (level n) (S z)) -> qeShort n<=qe<=qeShort n+8 ->
 fr<>FV -> (forall wz,Rows wz -> wz=ws) -> length ws=3+z ->
 (forall lo hi,Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx up)+39)<=lo -> hi+rowsGrow ws+4<=lin3e714_train.limit (Pnx up) ->
   lin3xs6_z_xb7_link.linkOK 10 (Pnx up) (lin3xs6_z_x07_lend.frontV v0) (F1,bb) lo hi ws) ->
 lin3xs6_z_x31_line.rootGuardFull n z CR qe v0 fr ->
 lin3xs6_z_xf3_lstep.lineRowsK n CR v0 (S QL) z fr qe Rows.
Proof.
 intros K N G E Nf Sh Len Lk (Rg & Pos). unfold lin3xs6_z_xf3_lstep.lineRowsK. cbv zeta. intros wz Mw. rewrite (Sh wz Mw). clear wz Mw Sh.
 pose proof (lin3xs6_z_x31_line.floor_full n z CR qe ws K N G E) as Fl. pose proof (lin3xs6_z_x31_line.high_full n z CR qe ws K N G E) as (Hh & Hc). pose proof (lin3xs6_z_x31_line.low_full n z CR qe ws K N G E) as Lw.
 pose proof N as (_ & _ & _ & _ & _ & Late).
 set (T:=dP (lin3e584_row.profile (level n) (S z))) in *.
 assert (Lo:Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx up)+39)<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top (level n) z). fold T. revert Fl. generalize T qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow d0k r0k CR (S QL)+rowsGrow ws+4<=lin3e714_train.limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe (lin3e714_train.limit up) (lin3e714_train.limit (Pnx up)) (rowsGrow ws) (rowGrow d0k r0k CR (S QL)). clear. intros. lia. }
 exists (qe-(2*(3+z)+1)),qe,bb,(F1,bb). split;[|split;[exact Len|split;[reflexivity|]]].
 - unfold lin3xs6_z_xb7_lend.guardsLK. rewrite Len.
   split;[exact Late|]. split;[exact Nf|].
   split;[revert Fl;generalize T qe;clear;intros;lia|]. split;[exact Rg|]. split;[exact (Lk _ _ Lo Hi)|exact Pos].
 - unfold lin3xs6_z_x07_lend.winV. rewrite Len. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0k) with up in W3.
   revert Lw Hh W2 W3. generalize T qe (((S QL)-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0k r0k CR (S QL)). clear. intros. lia.
Qed.
End RowsK.
Theorem line_from_third lowa lowb n0 z m wd hh rc cb lc lt qs hc P g ws all bb fr0 qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let C:=lin3x03_mid.cutDate m 3 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=C ->
 lin3xf3_root.thirdRootAt (S n) m ->
 (0<=@lin3h15_e505_pay.exitPay true (S k) C (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true (S k) C (S (S (2*m+4+2)))<=11*4^Z.of_nat (upperP (S k)))%Z ->
 (forall Q,Q<C -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3xs6_z_x07_site.passF (S n) (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) fr0 qe -> qeShort (S n)<=qe<=qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_x31_line.sizesFull (S n) (S z) (S C) ->
 lin3xf3_mid.midOrbitX (S n) m wd lc lt qs hc P g ws ->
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
 refine (lin3ya0_z_xf3_lstep.pair_step_lowRK lowa lowb n0 z hh rc cb m (S C) (lin3xf3_root.thirdRow (S n) m) wd (S QL) _ _
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb Rp St _ Start Run Out).
 refine (line_rows_link (S n) (S z) (S C) _ _ all _ _ bb K1 Sz Gr Near Nf Sh Len _ _).
 - rewrite (proj2 Sl). exact Lk.
 - destruct (lin3xs6_z_x31_line.root_window (S n) (S z) (S C) _ all K1 Sz Gr Near) as (Lo & Hi).
   exact (lin3xs6_z_xf3_guard.third_guard (S n) C QL _ K7 Rd Odd Cap (Nat.lt_le_incl _ _ Late) Zero Big (proj1 Sl) _ _ _ Nf Lo Hi).
Qed.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : baseX N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Lemma parts5 : lastT r=true /\ classT N r=true /\ lin3w48_c_y01g_num.sizeT 0 N (S z) (lQ r) (lQ r) (cutZ r+1)=true /\ rootsX N r=true /\ tableX N r=true.
Proof. pose proof T as H. unfold baseX in H. repeat rewrite lazy_and in H. tauto. Qed.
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
Proof. pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsX in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma last_z : Z.of_nat QL=lQ r. Proof. exact (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ turn_t)). Qed.
Lemma end_z : Z.of_nat endN=lQ r.
Proof. pose proof last_z as W. exact W. Qed.
Lemma room_s : startN<QL /\ forall Q,Q<startN -> lin3h05_origin.roomAtO true N Q.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsX in H. repeat rewrite lazy_and in H. destruct H as (((_ & E) & _) & _).
 exact (lin3w48_c_y01g_num.room_ok N startN (cutZ r+1)%Z (lQ r) (proj1 K) (proj1 (proj2 (proj2 (proj1 class_ok)))) start_z last_z E).
Qed.
Lemma cut_le : C<=startN. Proof. unfold startN. clear. lia. Qed.
Lemma room_c Q : Q<C -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply (proj2 room_s). pose proof cut_le as A. clear - H A. lia. Qed.
Lemma zero_t : (lin3e573_order.valueAt (d0 N) (r0 N) endN 0<=lin3e9_unit.AP (upperP ka))%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsX in H. repeat rewrite lazy_and in H. destruct H as ((_ & F) & _).
 exact (lin3ya0_z_w48_c_y01g_num.zero_ok ka endN (lQ r) ka7 end_z F).
Qed.
Lemma root_t : lT r=3 /\ lin3ya0_z_xf3_num.occ3T (level N) (2*lM r+7)=true.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 parts5)))) as H. unfold rootsX in H. repeat rewrite lazy_and in H. destruct H as (_ & O).
 pose proof (proj1 parts5) as E. unfold lastT in E. repeat rewrite lazy_and in E. split;[apply Nat.eqb_eq;tauto|exact O].
Qed.
Lemma third_t : lin3xf3_root.thirdRootAt N m /\
 (0<=@lin3h15_e505_pay.exitPay true ka (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true ka (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))<=11*4^Z.of_nat (upperP ka))%Z.
Proof.
 destruct root_t as (E3 & O). pose proof (proj1 room_s) as L. unfold startN in L. rewrite E3 in L.
 exact (lin3ya0_z_xf3_num.thirdRoot_ok N m (2*lM r+7)%Z ka7 ltac:(pose proof V as W;clear - W;lia) O L).
Qed.
Lemma limit_c Q : Q<C -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. rewrite (proj1 root_t) in H. exact (proj1 (proj1 third_t) Q H). Qed.
Lemma limits Q : Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. apply limit_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma rooms Q : Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Proof. intro H. apply room_c. unfold lin3x03_mid.cutDate. clear - H. lia. Qed.
Lemma table : rowsX ka (S (S z)) c (lin3w48_c_y01g_num.scaleZ ka) (lM r) (idx (lU r)) (quo (lU r)) D (cutZ r+1) (lQ r)=true.
Proof. exact (proj2 (proj2 (proj2 (proj2 parts5)))). Qed.
Let Qx := quo_range (lU r).
Let Ch := chain_ok N _ c m _ _ _ D _ _ V Qx table.
Let Nm := nums_ok N _ c m _ _ _ D _ _ ka7 V Qx table.
Let Sz := sizes_ok N _ c m _ _ _ D _ _ V Qx table.
Let Ti := ties_ok N _ c m _ _ _ D _ _ V Qx table.
Lemma late : startN<S endN.
Proof. pose proof (proj1 room_s) as H. unfold endN. clear - H. lia. Qed.
Lemma q_zero : q2=0.
Proof. pose proof (proj1 parts5) as E. unfold lastT in E. repeat rewrite lazy_and in E. destruct E as ((_ & A) & _). apply Z.eqb_eq in A. rewrite A. reflexivity. Qed.
Lemma two_lt : S (lin3e565_seed.thirdDate h2x)<m.
Proof.
 pose proof (proj1 parts5) as E. unfold lastT in E. repeat rewrite lazy_and in E. destruct E as (_ & A). apply Z.ltb_lt in A.
 pose proof (hx_z N _ c _ _ _ D _ _ Qx table) as Hx. pose proof V as W. unfold lin3e565_seed.thirdDate. clear - A Hx W. lia.
Qed.
Let Gz := growth_ok N _ c m _ _ _ D _ _ V Qx table startN endN start_z end_z.
Local Notation all := (lin3xs6_z_xf3_free.allX N (S (S z)) m h2x (HfOf D) (qfOf D)).
Definition orbit_t := lin3xf3_orbit.orbit_all N _ m h2x q2 c _ _ K ka_z Lf limits rooms Ch Nm Sz Ti q_zero two_lt.
Definition again_t := lin3xf3_orbit.again_all N _ m h2x q2 c _ _ K limits Ch Nm Sz q_zero two_lt.
Definition shape_t := lin3xf3_free.shape_all N _ m h2x q2 c _ _ Ch Ti.
Lemma count_t : length all=3+S z. Proof. rewrite lin3xf3_free.count_all. reflexivity. Qed.
Definition grow_t := lin3xs6_z_xf3_free.grow_all N _ m h2x q2 c _ _ K ka_z Ch q_zero two_lt startN endN late Gz.
Definition link_t := lin3xs6_z_xf3_free.link_all N _ m h2x q2 c _ _ K ka_z Lf limits Ch Nm Sz Ti q_zero two_lt startN endN late Gz.
Definition front_t := front_ok N _ c _ _ _ D _ _ Qx table.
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
Theorem core_third fr0 qe :
 lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe -> qeShort N<=qe<=qeShort N+8 ->
 exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst.
Proof.
 intros Pa Near. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 pose proof (lin3w48_c_y01g_num.full_ok N (S z) startN (lQ r) (cutZ r+1)%Z last_z start_z size_t) as Sf.
 pose proof zero_t as Zero. pose proof grow_t as Gr. pose proof room_c as Ro. pose proof low2c as Bg. unfold startN,endN in *. rewrite (proj1 root_t) in Sf,Gr,Ro,Bg.
 destruct third_t as (Th & Wd).
 refine (line_from_third lowa lowb (S (S z)) z m _ hh rc cb _ _ _ _ _ _ _ all 3 fr0 qe src dst0 class_low (proj1 (proj1 class_ok)) low3 mod_low K
   Lf low1 Bg Th Wd Ro Pa Near Zero Sf orbit_t (again_t (S m) (le_S _ _ (le_n _))) shape_t count_t _ Gr Start Run Out Hand).
 intros lo hi Lo Hi. rewrite <-front_t. exact (link_t lin3f27_link.FE lo hi ltac:(discriminate) Lo Hi).
Qed.
End Steps.
End Level.
Lemma fiveX N r : baseX N r=true -> 5<=N.
Proof. intro T. unfold baseX,classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Theorem cross_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> crossLine N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold crossLine in H. apply lazy_and in H. destruct H as (B & T). destruct (big N (fiveX N r T)) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (proj1 (class_ok z r T)) as (_ & (K9 & _) & K41 & _). pose proof (ka7 z r T) as K7. pose proof (turn_t z r T) as Tu.
 pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
 refine (core_third z r T src dst0 Start Run En _ _ (lin3xs6_z_x07_cross.pass_twoF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.two_ok _ _ K7 Tu B)) _).
 rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
Qed.
End WidthS.
