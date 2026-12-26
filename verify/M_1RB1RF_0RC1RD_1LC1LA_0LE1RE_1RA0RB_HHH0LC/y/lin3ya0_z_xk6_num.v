(* lin3ya0_z_xk6_num: lin3xk6_num, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3xk6_cap lin3ya0_z_xk6_cap lin3xk6_rows.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e565_seed lin3e573_order lin3e584_row lin3e83_law lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ya0_z_ex6u_c_w09_stepr lin3ex6u_s_four lin3ya0_z_ex6u_s_four lin3ex6u_s_lean lin3ya0_z_ex6u_s_lean lin3ex6u_s_lift lin3ya0_z_ex6u_s_lift lin3ex6u_s_pass lin3ya0_z_ex6u_s_pass lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v19_floor lin3v20_lfour lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3w10_line lin3xs6_z_w10_line lin3w48_c_x12_line lin3ya0_z_w48_c_x12_line lin3w48_c_x21_safe lin3ya0_z_w48_c_x21_safe lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_c_y01h_three lin3ya0_z_w48_c_y01h_three lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x03_tape lin3xs6_z_x03_tape lin3x07_cross lin3xs6_z_x07_cross lin3x07_four lin3xs6_z_x07_four lin3x07_lend lin3xs6_z_x07_lend lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x10_leanroot lin3x12_guard lin3xs6_z_x12_guard lin3x21_open lin3x28_full lin3xs6_z_x28_full lin3x31_empty lin3x31_guard lin3xs6_z_x31_guard lin3x31_line lin3xs6_z_x31_line lin3x32_frame lin3xs6_z_x32_frame lin3x32_line lin3xs6_z_x32_line lin3x32_one lin3xs6_z_x32_one lin3x38_three lin3xs6_z_x38_three lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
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
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require lin3xe5_rows lin3w48_fast lin3ya0_z_w48_fast lin3ex6u_fast lin3ya0_z_ex6u_fast.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require Import lin3xe5_num lin3ya0_z_xe5_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xk6_num.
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
Local Notation lineEntry := lin3xs6_z_x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition leanT2 (u q mu:Z) : bool :=
 lin3ya0_z_xk6_cap.bandZ ka 0 u (u/2) X &&& lin3ya0_z_w48_c_y01g_fast.zeroLZ ka 0 mu X &&& (0<=?u)%Z &&& (q=?0)%Z &&& (u+1<?mu)%Z.
Definition frontN : bool := match lastF c (qfOf D) 0 (S M) lin3f27_link.FV with lin3f27_link.F1 => true | _ => false end.
Definition numsTN : bool :=
 lin3ya0_z_w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& lin3ya0_z_w48_c_y01g_fast.tightLZ ka 1 (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 leanT2 (9+4*hx+qx) qx m &&& allZ (fun j=>cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Definition rowsTN (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontN &&& numsTN.
Definition numsFN : bool :=
 let tb:=lin3ya0_z_w48_fast.table ka X (S (S M)) in let g:=lin3ya0_z_w48_fast.getE ka X tb in
 lin3ya0_z_ex6u_fast.tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& lin3ya0_z_ex6u_fast.tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ya0_z_ex6u_fast.cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 leanT2 (9+4*hx+qx) qx m &&& allZ (fun j=>cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Theorem nums_lN : numsFN=numsTN.
Proof.
 unfold numsFN,numsTN. cbv zeta. rewrite !lin3ya0_z_w48_fast.get_eq,!lin3ya0_z_ex6u_fast.tight_l.
 rewrite (all_l1 (fun j=>lin3ya0_z_ex6u_fast.cornE (S j) (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)
  (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)) by (intro j;rewrite !lin3ya0_z_w48_fast.get_eq;apply lin3ya0_z_ex6u_fast.corn_l).
 rewrite (all_l1 (fun j=>cutF1 X (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (tz D j) (mz hx D j-1)%Z) (fun j=>cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z)) by (intro j;rewrite lin3ya0_z_w48_fast.get_eq;apply cut_l1).
 reflexivity.
Qed.
Definition rowsFN (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontN &&& numsFN.
Lemma rows_lN C Q : rowsFN C Q=rowsTN C Q. Proof. unfold rowsFN,rowsTN. rewrite nums_lN. reflexivity. Qed.
End Tests.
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
Hypothesis T : rowsTN ka M c X mZ hx qx D C Q=true.
Lemma parts : numsTN ka M c X mZ hx qx D=true /\ chainT M c mZ hx qx D=true /\ sizesT ka M c hx D=true /\ tiesT M c D=true /\ growT M X mZ hx qx D C Q=true /\ frontN M c D=true.
Proof. pose proof T as H. unfold rowsTN in H. repeat rewrite lazy_and in H. tauto. Qed.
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
Lemma cut_ok i u uz mu muz : Z.of_nat u=uz -> Z.of_nat mu=muz -> cutT1 ka X i uz muz=true -> lin3xe5_rows.cutNum1 ka i u mu.
Proof. exact (lin3ya0_z_xe5_num.cut_ok n K7 i u uz mu muz). Qed.
Lemma lean_ok u uz q qz mu muz : Z.of_nat u=uz -> Z.of_nat q=qz -> Z.of_nat mu=muz -> leanT2 ka X uz qz muz=true -> lin3xk6_rows.leanNum ka u q mu.
Proof.
 intros <- <- <- H. unfold leanT2 in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & _) & E) & F). apply Z.eqb_eq in E. apply Z.ltb_lt in F.
 pose proof (Nat.div_le_upper_bound u 2 u ltac:(discriminate) ltac:(clear;lia)) as I. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P.
 destruct (lin3ya0_z_xk6_cap.band_testL ka 0 u (u/2) _ _ _ K7 P eq_refl (Nat2Z.inj_div u 2) I A) as (A1 & A2).
 rewrite lin3ya0_z_w48_c_y01g_fast.zero_eq in B. pose proof (lin3ya0_z_w48_c_x12_line.zero_testL ka 0 mu _ _ K7 P eq_refl B) as B1.
 split;[exact A1|]. split;[exact A2|]. split;[exact B1|]. split;[clear - E;lia|clear - F;lia].
Qed.
Theorem nums_ok : lin3xk6_rows.rowNumsN ka M m h2x q2 c Hf qf.
Proof.
 pose proof (proj1 parts) as H. unfold numsTN in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 rewrite lin3ya0_z_w48_c_y01g_fast.tight_eq in A,B. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. pose proof hx_z as Hx. pose proof qx_z as Q2. pose proof c_lt as CM. pose proof sizes_ok as (_ & _ & _ & Sz).
 split;[|split;[|split;[|split]]].
 - apply (lin3ya0_z_w48_c_x21_safe.tight_testL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x) _ _ _ K7 P) in A;[exact A|unfold lin3ex6u_y01h_rows.U2|unfold lin3ex6u_y01h_rows.K2|unfold lin3ex6u_y01h_rows.U2,lin3ex6u_y01h_rows.K2];clear - Hx Q2;lia.
 - pose proof (hf_z 0 (Nat.le_0_l _)) as V. pose proof (qf_z 0) as W.
   apply (lin3ya0_z_w48_c_x21_safe.tight_testL ka 1 (lin3ex6u_y01h_rows.Uf Hf qf 0) (lin3ex6u_y01h_rows.Kf Hf 0) _ _ _ K7 P) in B;[exact B|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - intros j J. pose proof (hf_z (S j) J) as V. pose proof (qf_z (S j)) as W. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. cbv beta in L. rewrite lin3ya0_z_w48_c_y01g_fast.corn_eq in L.
   apply (lin3ya0_z_w48_c_x12_line.corn_testL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf (S j)) (lin3ex6u_y01h_rows.Kf Hf (S j)) _ _ _ K7 P) in L;[exact L|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - exact (lean_ok _ _ _ _ _ _ dt2_z qx_z EM F).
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
Theorem front_ok : lastF c qf 0 (S M) FV=F1.
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts))))) as H. unfold frontN in H.
 destruct (lastF c (qfOf D) 0 (S M) FV);solve[reflexivity|discriminate H].
Qed.
End Meaning.
End WidthS.
