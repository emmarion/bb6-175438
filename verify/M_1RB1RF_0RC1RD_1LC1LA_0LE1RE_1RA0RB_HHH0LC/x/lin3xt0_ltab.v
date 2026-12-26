(* lin3xt0_ltab (stage lin3xt0): THE LINE'S ROW TABLE WITH TALL ROWS, numbers to rowsLinked.  Text of lin3xk4_num, edited: the cut test of a row (row two included) is the old cutT1 or the tall test tallLT.
   any_num: row j, j a variable; table_linked: any fronts; dates_linked: rows cut or tied as their dates say. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e565_seed lin3e573_order lin3e584_row lin3e83_law lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ex6u_s_four lin3ex6u_s_lean lin3ex6u_s_lift lin3ex6u_s_pass lin3ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3v19_floor lin3v20_lfour lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3w10_line lin3w48_c_x12_line lin3w48_c_x21_safe lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x03_ltwo lin3x03_mid lin3x03_tape lin3x07_cross lin3x07_four lin3x07_lend lin3x07_short lin3x07_site lin3x08_ready lin3x10_leanroot lin3x12_guard lin3x21_open lin3x28_full lin3x31_empty lin3x31_guard lin3x31_line lin3x32_frame lin3x32_line lin3x32_one lin3x38_three lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
Local Opaque lin3e671_law.rootDate.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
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
Local Opaque upperP.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation F1 := lin3f27_link.F1.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xf2_free.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
From L3 Require lin3xe5_rows lin3w48_fast lin3ex6u_fast.
From L3 Require Import lin3ex6u_base.
From L3 Require lin3xf2_rows.
From L3 Require Import lin3xe5_num.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From L3 Require lin3xg2_rows lin3xg2_low lin3xg2_free lin3xg2_kind.
From L3 Require Import lin3xf2_num.
(* two older front functions are instances of lastG *)
Lemma last_M s qf a : forall i fr,lin3xg2_free.lastG (frontAtM s qf) i a fr=lastM s qf i a fr.
Proof. induction a as [|a IH];intros i fr;[reflexivity|]. exact (IH (S i) _). Qed.
Lemma last_F c qf a : forall i fr,lin3xg2_free.lastG (frontAt c qf) i a fr=lastF c qf i a fr.
Proof. induction a as [|a IH];intros i fr;[reflexivity|]. exact (IH (S i) _). Qed.
Lemma all_of (f:nat->bool) a : (forall j,j<a -> f j=true) -> allZ f (List.seq 0 a)=true.
Proof.
 intro H. assert (G:forall l,(forall x,List.In x l -> f x=true) -> allZ f l=true).
 { induction l as [|x l IH];intro A;[reflexivity|]. cbn [lin3y01h_cap.allZ]. rewrite lazy_and. exact (conj (A x (or_introl eq_refl)) (IH (fun y Y=>A y (or_intror Y)))). }
 apply G. intros x Hx. apply H. apply List.in_seq in Hx. exact (proj2 Hx).
Qed.
From L3 Require lin3xg2_num lin3xk4_rows lin3xk4_kind lin3xt0_lkind lin3xt0_lnum.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Base.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Local Notation chainW := (lin3xg2_num.chainW M c m hx qx D).
(* what every table is asked: as lin3xg2_num.baseRows, but every row from three up shows its PRICE number (tightLZ), no corner number *)
Definition baseLT (C Q:Z) : bool := chainW &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&&
 lin3w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&&
 allZ (fun j=>lin3w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)).
(* the test of a tall row at index i: toll at the half marker, marker 0 at the last visit *)
Definition tallLT (i:nat) (u mu:Z) : bool := (9<=?u)%Z &&& lin3xt0_lnum.W48.tollLT2 ka i u (u/2)%Z X &&& lin3w48_c_y01g_fast.zeroLZ ka i mu X.
(* a cut row: the old test or the tall one *)
Definition cutLT (i:nat) (u mu:Z) : bool := if cutT1 ka X i u mu then true else tallLT i u mu.
End Base.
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
Hypothesis T : baseLT ka M c X mZ hx qx D C Q=true.
Lemma parts : lin3xg2_num.chainW M c mZ hx qx D=true /\ sizesT ka M c hx D=true /\ tiesT M c D=true /\ growT M X mZ hx qx D C Q=true /\
 lin3w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X=true /\ allZ (fun j=>lin3w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M))=true.
Proof. pose proof T as H. unfold baseLT in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma hx_z : Z.of_nat h2x=hx.
Proof. pose proof (proj1 (proj2 parts)) as S. unfold sizesT in S. repeat rewrite lazy_and in S. destruct S as ((A & _) & _). apply Z.leb_le in A. apply Z2Nat.id. clear - A. lia. Qed.
Lemma qx_z : Z.of_nat q2=qx. Proof. apply Z2Nat.id. exact (proj1 Qx). Qed.
Lemma hf_z j : j<=M -> Z.of_nat (Hf j)=hzOf D j.
Proof.
 intro J. pose proof (proj1 (proj2 parts)) as S. unfold sizesT in S. repeat rewrite lazy_and in S. destruct S as (_ & A).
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
Theorem chain_ok : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Proof.
 pose proof (proj1 parts) as H. unfold lin3xg2_num.chainW in H. repeat rewrite lazy_and in H. destruct H as ((A & E) & G).
 apply Z.ltb_lt in A. apply Nat.ltb_lt in G. split;[|split].
 - pose proof dt2_z as W. clear - A W EM. lia.
 - intros j J. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. apply Z.leb_le in L. pose proof (dt_z j J) as W. pose proof (mf_z j (Nat.le_le_succ_r _ _ J)) as V. clear - L W V. lia.
 - exact G.
Qed.
Lemma c_lt : c<M. Proof. exact (proj2 (proj2 chain_ok)). Qed.
Theorem sizes_ok : lin3ex6u_y01h_orbit.rowSizes ka h2x q2 c Hf qf.
Proof.
 pose proof (proj1 (proj2 parts)) as H. unfold sizesT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & _).
 apply Z.leb_le in A. pose proof c_lt as CM. split;[|split;[exact qf_le|split]].
 - pose proof qx_z as E. clear - E Qx. lia.
 - pose proof hx_z as E. clear - E A. lia.
 - intros j J. pose proof (all_seq _ _ _ B j ltac:(clear - J;lia)) as L. apply Z.leb_le in L. pose proof (hf_z j ltac:(clear - J CM;lia)) as V. clear - L V. lia.
Qed.
Theorem ties_ok : lin3ex6u_y01h_orbit.rowTies M c Hf qf.
Proof.
 pose proof (proj1 (proj2 (proj2 parts))) as H. unfold tiesT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & E).
 apply Z.eqb_eq in B. apply Z.ltb_lt in E. pose proof c_lt as CM. split;[|split].
 - intros j J. pose proof (all_seq _ _ _ A j ltac:(clear - J CM;lia)) as L. apply Z.eqb_eq in L.
   pose proof (dt_z (S j) ltac:(clear - J;lia)) as W. pose proof (hf_z j ltac:(clear - J;lia)) as V. clear - L W V. lia.
 - pose proof (hf_z M (le_n _)) as V. clear - B V. lia.
 - pose proof (hf_z c (Nat.lt_le_incl _ _ CM)) as V. assert (P:Z.of_nat (4^(M-c))=(4^Z.of_nat (M-c))%Z) by (rewrite Nat2Z.inj_pow;reflexivity).
   pose proof (Nat.pow_nonzero 4 (M-c) ltac:(discriminate)) as Q0. revert E V P Q0. generalize (4^(M-c)) (4^Z.of_nat (M-c))%Z. clear. intros. lia.
Qed.
Lemma cut_ok i u uz mu muz : Z.of_nat u=uz -> Z.of_nat mu=muz -> cutT1 ka X i uz muz=true -> lin3xe5_rows.cutNum1 ka i u mu.
Proof.
 intros <- <- H. unfold cutT1 in H. repeat rewrite lazy_and in H. destruct H as (((A & B) & E) & F). apply Z.leb_le in A.
 assert (E1:Z.of_nat (u/2)=(Z.of_nat u/2)%Z) by exact (Nat2Z.inj_div u 2).
 assert (L:2<=u/2) by (apply Nat.div_le_lower_bound;[discriminate|clear - A;lia]).
 assert (E2:Z.of_nat (u/2-2)=(Z.of_nat u/2-2)%Z) by (rewrite <-E1;clear - L;lia).
 assert (E3:Z.of_nat (u/2-1)=(Z.of_nat u/2-1)%Z) by (rewrite <-E1;clear - L;lia).
 pose proof (Nat.div_le_upper_bound u 2 u ltac:(discriminate) ltac:(clear;lia)) as I.
 pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. split;[|split].
 - rewrite lin3w48_c_y01g_fast.high_eq in B. exact (lin3w48_c_x12_line.high_testL ka i u (u/2) _ _ _ K7 P eq_refl E1 I B).
 - destruct (lin3w48_c_y01g_fast.highLZ ka i (Z.of_nat u) (Z.of_nat u/2-1) X) eqn:G.
   + exists (u/2-1). split;[clear - L;lia|]. rewrite lin3w48_c_y01g_fast.high_eq in G.
     exact (lin3w48_c_x12_line.high_testL ka i u (u/2-1) _ _ _ K7 P eq_refl E3 (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) I) G).
   + exists (u/2-2). split;[clear - L;lia|]. rewrite lin3w48_c_y01g_fast.high_eq in E.
     exact (lin3w48_c_x12_line.high_testL ka i u (u/2-2) _ _ _ K7 P eq_refl E2 (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) I) E).
 - rewrite lin3w48_c_y01g_fast.zero_eq in F. exact (lin3w48_c_x12_line.zero_testL ka i mu _ _ K7 P eq_refl F).
Qed.
Lemma tight_two : lin3x21_safe.tightL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x).
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 parts))))) as A. rewrite lin3w48_c_y01g_fast.tight_eq in A. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P. pose proof hx_z as Hx. pose proof qx_z as Q2.
 apply (lin3w48_c_x21_safe.tight_testL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x) _ _ _ K7 P) in A;[exact A|unfold lin3ex6u_y01h_rows.U2|unfold lin3ex6u_y01h_rows.K2|unfold lin3ex6u_y01h_rows.U2,lin3ex6u_y01h_rows.K2];clear - Hx Q2;lia.
Qed.
Lemma tights : forall j,j<=M -> lin3x21_safe.tightL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf j) (lin3ex6u_y01h_rows.Kf Hf j).
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 parts))))) as E. pose proof (lin3w48_c_y01g_num.scale_ok ka) as P.
 intros j J. pose proof (hf_z j J) as V. pose proof (qf_z j) as W. pose proof (all_seq _ _ _ E j ltac:(clear - J;lia)) as L. cbv beta in L. rewrite lin3w48_c_y01g_fast.tight_eq in L.
   apply (lin3w48_c_x21_safe.tight_testL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf j) (lin3ex6u_y01h_rows.Kf Hf j) _ _ _ K7 P) in L;[exact L|unfold lin3ex6u_y01h_rows.Uf|unfold lin3ex6u_y01h_rows.Kf|unfold lin3ex6u_y01h_rows.Uf,lin3ex6u_y01h_rows.Kf];clear - V W;lia.
Qed.
Lemma grow_ext P du dm ev fm a : forall i,(forall j,i<=j<i+a -> du j=ev j /\ dm j=fm j) -> growS P du dm i a=growS P ev fm i a.
Proof.
 induction a as [|a IH];intros i E;[reflexivity|]. cbn [growS]. destruct (E i ltac:(clear;lia)) as (-> & ->).
 rewrite (IH (S i));[reflexivity|]. intros j J. apply E. clear - J. lia.
Qed.
Theorem growth_ok CR QL : Z.of_nat CR=C -> Z.of_nat QL=Q ->
 growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QL) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mf h2x Hf j)).
Proof.
 intros EC EQ. pose proof (proj1 (proj2 (proj2 (proj2 parts)))) as H. unfold growT in H. apply Z.leb_le in H.
 unfold growthZ. change (Z.of_nat (P0K ka)) with (lin3e83_law.pK ka). rewrite (lin3w48_c_y01g_num.scale_ok ka),EC,EQ,EM,dt2_z.
 rewrite (grow_ext X _ _ (tz D) (mz hx D) (S M) 0);[exact H|]. intros j J. split;[apply dt_z|apply mf_z];clear - J;lia.
Qed.
Hypothesis K : 9<=ka<=ka.
Hypothesis KM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q0,Q0<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q0.
Local Notation kindL := (lin3xt0_lkind.kindL n h2x c Hf qf).
Lemma three_num : lin3xg2_rows.rowThree n Hf qf.
Proof. exact (lin3xg2_low.three_low n M m h2x q2 c Hf qf K Lf Lim chain_ok tight_two (tights 0 (Nat.le_0_l _))). Qed.
Lemma Rect : forall j,j<=M -> lin3x17_row.rowRect (lin3i31_tower.dscG ka j) (lin3ex6u_y01h_rows.rowW ka j)
 (lin3e570_ready.childClock (lin3i27_grow.lowD (lin3e41_fin.d3K ka 80 80 0) (lin3i31_tower.dscG ka) j) (lin3i27_grow.lowR n (lin3e41_fin.d3K ka 80 80 0) (lin3i31_tower.dscG ka) j)) (8+4*Hf j+qf j) (5+2*Hf j).
Proof. exact (lin3xk4_rows.rects_tight n M m h2x q2 c Hf qf K KM chain_ok three_num (fun j J=>tights (S j) J)). Qed.
(* KIND 1 from the table: the cut test of a row whose date is under its deadline *)
Theorem cut_num j : j<=c -> (tz D j<mz hx D j)%Z -> cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z=true -> kindL j (fun _=>lin3x12_guard.cutFront (qf j)).
Proof.
 intros J Lt L. pose proof c_lt as CM. pose proof (dt_z j ltac:(clear - J CM;lia)) as W. pose proof (mf_z j ltac:(clear - J CM;lia)) as V.
 apply lin3xt0_lkind.kind_old. eapply lin3xk4_kind.kind_cut;try eassumption;[exact chain_ok|exact sizes_ok|exact Rect|clear - Lt W V;lia|].
 refine (cut_ok (S j) _ _ _ _ W _ L). pose proof (hf_z j ltac:(clear - J CM;lia)) as Z0. unfold tz in Lt. pose proof (proj1 (quo_range (List.nth j D 9%Z))) as Z1. unfold qzOf in Lt. clear - Lt V Z0 Z1. lia.
Qed.
Lemma tall_ok i u uz mu muz : Z.of_nat u=uz -> Z.of_nat mu=muz -> tallLT ka X i uz muz=true -> lin3xt0_lkind.tallNum n i u mu.
Proof.
 intros <- <- H. unfold tallLT in H. repeat rewrite lazy_and in H. destruct H as ((_ & B) & F). pose proof (lin3w48_c_y01g_num.scale_ok ka) as P.
 assert (E1:Z.of_nat (u/2)=(Z.of_nat u/2)%Z) by exact (Nat2Z.inj_div u 2). split.
 - exact (lin3xt0_lnum.W48.toll_testL2 ka i u (u/2) _ _ _ K7 P eq_refl E1 (lin3xt0_lkind.half_le u) B).
 - rewrite lin3w48_c_y01g_fast.zero_eq in F. exact (lin3w48_c_x12_line.zero_testL ka i mu _ _ K7 P eq_refl F).
Qed.
(* KIND tall from the table *)
Theorem tall_num j : j<=c -> (tz D j<mz hx D j)%Z -> tallLT ka X (S j) (tz D j) (mz hx D j-1)%Z=true -> kindL j (fun _=>lin3x12_guard.cutFront (qf j)).
Proof.
 intros J Lt L. pose proof c_lt as CM. pose proof (dt_z j ltac:(clear - J CM;lia)) as W. pose proof (mf_z j ltac:(clear - J CM;lia)) as V.
 eapply lin3xt0_lkind.kind_tall;try eassumption;[exact chain_ok|exact sizes_ok|exact Rect|clear - Lt W V;lia|].
 refine (tall_ok (S j) _ _ _ _ W _ L). pose proof (hf_z j ltac:(clear - J CM;lia)) as Z0. unfold tz in Lt. pose proof (proj1 (quo_range (List.nth j D 9%Z))) as Z1. unfold qzOf in Lt. clear - Lt V Z0 Z1. lia.
Qed.
Theorem any_num j : j<=c -> (tz D j<mz hx D j)%Z -> cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z=true -> kindL j (fun _=>lin3x12_guard.cutFront (qf j)).
Proof. intros J Lt L. unfold cutLT in L. destruct (cutT1 _ _ _ _ _) eqn:E;[exact (cut_num j J Lt E)|exact (tall_num j J Lt L)]. Qed.
(* KIND 2 from the table: date = deadline *)
Theorem tie_num j : j<=M -> tz D j=mz hx D j -> kindL j (lin3x20_guard.tieFront3 (qf j)).
Proof.
 intros J E. pose proof (dt_z j J) as W. pose proof (mf_z j (Nat.le_le_succ_r _ _ J)) as V.
 apply lin3xt0_lkind.kind_old. refine (lin3xk4_kind.kind_tie n M h2x q2 c Hf qf K sizes_ok Rect j J _). clear - E W V. lia.
Qed.
Theorem above_num j : c<j<=M -> kindL j (lin3x20_guard.tieFront3 (qf j)).
Proof. intro J. apply lin3xt0_lkind.kind_old. exact (lin3xk4_kind.kind_above n M h2x q2 c Hf qf K sizes_ok ties_ok Rect j J). Qed.
Hypothesis Room : forall Q0,Q0<=4*m+11 -> lin3h05_origin.roomAtO true n Q0.
Hypothesis Hcap : (Z.of_nat ka<=1072000000)%Z.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis EC : Z.of_nat CR=C.
Hypothesis EQ : Z.of_nat QE=Q.
Theorem table_linked ff : cutLT ka X 0 (9+4*hx+qx) mZ=true -> (forall j,j<=M -> kindL j (ff j)) -> lin3xg2_free.lastG ff 0 (S M) (lin3x12_guard.cutFront q2)=F1 -> lin3xt0_lkind.rowsLinked n m CR QE.
Proof.
 intros T2 Kd Fr.
 assert (Two:(lin3e227_upper.tollL (lin3e41_tow.dP (lin3e41_fin.d3K ka 80 80 0))<=lin3e570_row.rowPrice (lin3e41_fin.d3K ka 80 80 0) (@lin3h22_values.amountAt true ka 0) (dt2 h2x q2))%Z /\
  lin3xt0_lkind.rowLink (lin3e41_fin.d3K ka 80 80 0) (@lin3h22_values.amountAt true ka 0) (lin3e565_seed.thirdDate h2x+q2) (S m) (lin3i38_kept.cutFields (lin3e41_fin.d3K ka 80 80 0) (@lin3h22_values.amountAt true ka 0) h2x q2) (fun _=>lin3x12_guard.cutFront q2)).
 { unfold cutLT in T2. destruct (cutT1 _ _ _ _ _) eqn:E.
   - eapply lin3xt0_lkind.two_old;try eassumption;[exact chain_ok|exact sizes_ok|exact tight_two|exact (cut_ok 0 _ _ _ _ dt2_z EM E)].
   - eapply lin3xt0_lkind.two_tall;try eassumption;[exact chain_ok|exact sizes_ok|exact tight_two|exact (tall_ok 0 _ _ _ _ dt2_z EM T2)]. }
 eapply lin3xt0_lkind.rows_linked;try eassumption;[exact chain_ok|exact sizes_ok|exact ties_ok|exact tight_two|exact Rect|exact (growth_ok CR QE EC EQ)|exact (proj1 Two)|exact (proj2 Two)].
Qed.
(* the case all known line levels are in: a row is cut or tied as its own date says; only the CUT rows are asked their numbers *)
Theorem dates_linked : cutLT ka X 0 (9+4*hx+qx) mZ=true -> (forall j,j<=c -> kindZ hx D j=true -> cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z=true) -> frontM M hx qx D=true -> lin3xt0_lkind.rowsLinked n m CR QE.
Proof.
 intros T2 Cu Fr. apply (table_linked (frontAtM (kindZ hx D) qf) T2).
 - intros j J. pose proof (dt_z j J) as W. pose proof (mf_z j (Nat.le_le_succ_r _ _ J)) as V. pose proof (proj1 (proj2 chain_ok) j J) as L.
   unfold frontAtM. destruct (kindZ hx D j) eqn:E.
   + assert (Lt:(tz D j<mz hx D j)%Z) by (apply Z.ltb_lt;exact E).
     destruct (Nat.le_gt_cases j c) as [A|A];[exact (any_num j A Lt (Cu j A E))|exfalso].
     destruct j as [|i];[clear - A;lia|]. pose proof (proj1 ties_ok i ltac:(clear - A J;lia)) as T1. cbn [lin3ex6u_y01h_rows.Mf] in V. clear - T1 W V Lt. lia.
   + apply (tie_num j J). unfold kindZ in E. apply Z.ltb_ge in E. clear - E W V L. lia.
 - rewrite last_M. unfold frontM in Fr. destruct (lastM (kindZ hx D) (qfOf D) 0 (S M) (lin3x12_guard.cutFront q2));solve[reflexivity|discriminate Fr].
Qed.
End Meaning.
