(* lin3xt3_lnum (written by work/lin3xt3/gen_line.py): the row tests where every row above the tie may be unpaid at its first date (stateT; e2: row two, e j: row j+3), and what they mean (rowNumsV); rowsFV is the fast form *)
From L3 Require lin3xb7_cap lin3xf4_cap lin3xt3_lcap lin3xt3_lcut lin3xt3_lrows lin3xt3_lfree.

From L3 Require lin3xf4_cap lin3xt3_lrows.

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
From L3 Require lin3xe5_rows lin3w48_fast lin3ex6u_fast.
From L3 Require Import lin3ex6u_base.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From L3 Require Import lin3xe5_num.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z) (e2:bool) (e:nat->bool).
(* the price of an unpaid row, table index i, first date u: date 2 mod 4 / dates 1 and 3 mod 4 *)
Definition lowOK (i:nat) (u:Z) : bool := if Nat.leb i 1 then true else lin3xt3_lcap.lowGZ ka i u (u/2) X.
Definition evenT (i:nat) (u:Z) : bool := lin3xf4_cap.underGZ ka i u (u/2) X &&& lowOK i u.
Definition oddT (i:nat) (u:Z) : bool := lin3xb7_cap.capGZ 3 ka i u (u/2) X.
Definition priceT (i:nat) (u q:Z) : bool := if (q=?1)%Z then evenT i u else if (q=?0)%Z then oddT i u else if (q=?2)%Z then oddT i u else false.
Definition stateT (b:bool) (i:nat) (u q mu:Z) : bool := if b then cutT1 ka X i (u+1) mu &&& priceT i u q &&& (0<=?u)%Z &&& (u+1<?mu)%Z else cutT1 ka X i u mu.
Definition stateF (b:bool) (i:nat) (t:lin3w48_fast.ent) (u q mu:Z) : bool := if b then cutF1 X t (u+1) mu &&& priceT i u q &&& (0<=?u)%Z &&& (u+1<?mu)%Z else cutF1 X t u mu.
Lemma state_l b i u q mu : stateF b i (lin3w48_fast.direct ka X i) u q mu=stateT b i u q mu.
Proof. unfold stateF,stateT. rewrite !cut_l1. reflexivity. Qed.
Definition numsTV : bool :=
 lin3w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& lin3w48_c_y01g_fast.tightLZ ka 1 (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 stateT e2 0 (9+4*hx+qx) qx m &&& allZ (fun j=>stateT (e j) (S j) (tz D j) (qzOf D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Definition frontTV : bool := match lin3xt3_lfree.lastE c (qfOf D) e 0 (S M) (lin3xt3_lcut.frontOf e2 (Z.to_nat qx)) with lin3f27_link.F1 => true | _ => false end.
Definition rowsTV (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontTV &&& numsTV.
Definition numsFV : bool :=
 let tb:=lin3w48_fast.table ka X (S (S M)) in let g:=lin3w48_fast.getE ka X tb in
 lin3ex6u_fast.tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& lin3ex6u_fast.tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ex6u_fast.cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 stateF e2 0 (g 0%nat) (9+4*hx+qx) qx m &&& allZ (fun j=>stateF (e j) (S j) (g (S j)) (tz D j) (qzOf D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Theorem nums_lV : numsFV=numsTV.
Proof.
 unfold numsFV,numsTV. cbv zeta. rewrite !lin3w48_fast.get_eq,!lin3ex6u_fast.tight_l,state_l.
 rewrite (all_l1 (fun j=>lin3ex6u_fast.cornE (S j) (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S j)) (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)
  (fun j=>lin3w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)) by (intro j;rewrite !lin3w48_fast.get_eq;apply lin3ex6u_fast.corn_l).
 rewrite (all_l1 (fun j=>stateF (e j) (S j) (lin3w48_fast.getE ka X (lin3w48_fast.table ka X (S (S M))) (S j)) (tz D j) (qzOf D j) (mz hx D j-1)%Z) (fun j=>stateT (e j) (S j) (tz D j) (qzOf D j) (mz hx D j-1)%Z)) by (intro j;rewrite lin3w48_fast.get_eq;apply state_l).
 reflexivity.
Qed.
Definition rowsFV (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontTV &&& numsFV.
Lemma rows_lV C Q : rowsFV C Q=rowsTV C Q. Proof. unfold rowsFV,rowsTV. rewrite nums_lV. reflexivity. Qed.
End Tests.
Section Meaning.
Variables (n M c m:nat) (mZ hx qx:Z) (D:list Z) (C Q:Z) (e2:bool) (e:nat->bool).
Local Notation ka := (level n).
Local Notation X := (lin3w48_c_y01g_num.scaleZ (level n)).
Local Notation h2x := (Z.to_nat hx).
Local Notation q2 := (Z.to_nat qx).
Local Notation Hf := (HfOf D).
Local Notation qf := (qfOf D).
Hypothesis K7 : 7<=ka.
Hypothesis EM : Z.of_nat m=mZ.
Hypothesis Qx : (0<=qx<=3)%Z.
Hypothesis T : rowsTV ka M c X mZ hx qx D e2 e C Q=true.
Lemma parts : numsTV ka M c X mZ hx qx D e2 e=true /\ chainT M c mZ hx qx D=true /\ sizesT ka M c hx D=true /\ tiesT M c D=true /\ growT M X mZ hx qx D C Q=true /\ frontTV M c qx D e2 e=true.
Proof. pose proof T as H. unfold rowsTV in H. repeat rewrite lazy_and in H. tauto. Qed.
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
Proof. exact (lin3xe5_num.cut_ok n K7 i u uz mu muz). Qed.
Lemma state_ok b i u uz q qz mu muz : Z.of_nat u=uz -> Z.of_nat q=qz -> Z.of_nat mu=muz -> stateT ka X b i uz qz muz=true -> lin3xt3_lrows.stateNum b ka i u q mu.
Proof.
 intros Eu Eq Em H. destruct b;cbn [stateT lin3xt3_lrows.stateNum] in *;[|exact (cut_ok i u uz mu muz Eu Em H)]. subst uz qz muz.
 repeat rewrite lazy_and in H. destruct H as (((A & B) & _) & F). apply Z.ltb_lt in F.
 destruct (cut_ok i (S u) (Z.of_nat u+1)%Z mu _ ltac:(clear;lia) eq_refl A) as (A1 & A2 & A3).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[|clear - F;lia]. pose proof (lin3w48_c_y01g_num.scale_ok ka) as Sc.
 assert (Hu:u/2<=u) by (apply Nat.div_le_upper_bound;[discriminate|clear;lia]).
 assert (Od:oddT ka X i (Z.of_nat u)=true -> lin3xb7_cap.capG 3 ka i u (u/2)) by (intro G;exact (lin3xb7_cap.cap_testL 3 3 ka i u (u/2) _ _ _ K7 Sc eq_refl (Nat2Z.inj_div u 2) Hu eq_refl G)).
 unfold priceT in B. destruct (Z.of_nat q=?1)%Z eqn:E1;[|destruct (Z.of_nat q=?0)%Z eqn:E0;[|destruct (Z.of_nat q=?2)%Z eqn:E2;[|discriminate B]]].
 - apply Z.eqb_eq in E1. left. split;[clear - E1;lia|]. unfold evenT in B. apply lazy_and in B. destruct B as (B & L).
   split;[exact (lin3xf4_cap.under_testL ka i u (u/2) _ _ _ K7 Sc eq_refl (Nat2Z.inj_div u 2) Hu B)|]. unfold lowOK in L. destruct (Nat.leb i 1) eqn:I;[left;exact (proj1 (Nat.leb_le _ _) I)|right].
   exact (lin3xt3_lcap.low_testL ka i u (u/2) _ _ _ K7 Sc eq_refl (Nat2Z.inj_div u 2) Hu L).
 - apply Z.eqb_eq in E0. right. split;[left;clear - E0;lia|exact (Od B)].
 - apply Z.eqb_eq in E2. right. split;[right;clear - E2;lia|exact (Od B)].
Qed.
Theorem nums_ok : lin3xt3_lrows.rowNumsV ka M m h2x q2 c Hf qf e2 e.
Proof.
 pose proof (proj1 parts) as H. unfold numsTV in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 rewrite lin3w48_c_y01g_fast.tight_eq in A,B. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. pose proof hx_z as Hx. pose proof qx_z as Q2. pose proof c_lt as CM. pose proof sizes_ok as (_ & _ & _ & Sz).
 split;[|split;[|split;[|split]]].
 - apply (lin3w48_c_x21_safe.tight_testL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x) _ _ _ K7 P) in A;[exact A|unfold lin3ex6u_y01h_rows.U2|unfold lin3ex6u_y01h_rows.K2|unfold lin3ex6u_y01h_rows.U2,lin3ex6u_y01h_rows.K2];clear - Hx Q2;lia.
 - pose proof (hf_z 0 (Nat.le_0_l _)) as V. pose proof (qf_z 0) as W.
   apply (lin3w48_c_x21_safe.tight_testL ka 1 (lin3ex6u_y01h_rows.Uf Hf qf 0) (lin3ex6u_y01h_rows.Kf Hf 0) _ _ _ K7 P) in B;[exact B|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - intros j J. pose proof (hf_z (S j) J) as V. pose proof (qf_z (S j)) as W. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. cbv beta in L. rewrite lin3w48_c_y01g_fast.corn_eq in L.
   apply (lin3w48_c_x12_line.corn_testL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf (S j)) (lin3ex6u_y01h_rows.Kf Hf (S j)) _ _ _ K7 P) in L;[exact L|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
 - exact (state_ok e2 0 _ _ _ _ _ _ dt2_z qx_z EM F).
 - intros j J. pose proof (all_seq _ _ _ G j ltac:(clear - J;lia)) as L.
   refine (state_ok (e j) (S j) _ _ _ _ _ _ (dt_z j ltac:(clear - J CM;lia)) (qf_z j) _ L). rewrite <-(mf_z j ltac:(clear - J CM;lia)).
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
Theorem front_ok : lin3xt3_lfree.lastE c qf e 0 (S M) (lin3xt3_lcut.frontOf e2 q2)=F1.
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts))))) as H. unfold frontTV in H.
 destruct (lin3xt3_lfree.lastE c (qfOf D) e 0 (S M) (lin3xt3_lcut.frontOf e2 (Z.to_nat qx)));solve[reflexivity|discriminate H].
Qed.
End Meaning.
