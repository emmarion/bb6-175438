(* lin3ya3_incl, by hand (stage lin3ya3): THE OLD PRODUCT FORMS ARE CONTAINED IN prodT AND lineT.  Twin of lin3ya0_old.incl_allR9: ALL tables, no side condition, at 1024 bits.
   Pinch and fold: prodLevelT, prodAny (lin3xs4), prodLevelM, prodAnyM (lin3xu1), prodFullT (lin3xs8).  Line: lineProdT (lin3xs4), lineProdM (lin3xu1), liftAll, liftZero (lin3exeb, lin3exe), the first liftAll of lin3xd3 through conv.
   The tests are not equal: prodT's row tests carry one floor more (over20E); so equality for the parts without it, implication for the rest.  No level, no step bound. *)
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3w48_fast lin3xs4_reg lin3xu1_four lin3xh0_reg lin3ya0_width lin3ya0_free lin3ya3_prod lin3ya3_line lin3ya3_swap.
From L3 Require lin3exe_keep lin3xd3_level lin3x43_level lin3y01h_cap lin3xk4_wide lin3ya0_z_xk4_wide lin3ya0_z_w48_fast lin3xe2_num lin3xe2_test lin3ya0_z_xe2_test lin3ya0_z_xe2_num lin3ya3_z_xe2_test lin3ya3_z_xe2_num lin3ya3_z_xs4_reg lin3ya3_z_xu1_four lin3ya3_z_exv_num lin3exv_num lin3xs4_over lin3xu1_prod lin3xs8_prod lin3xs8_test lin3ya3_z_xs8_test lin3xs6_caps lin3ya0_eq0 lin3ya0_eq1 lin3xh0_line lin3xu1_pass lin3exe_level lin3exe_zero lin3exeb_level.
Local Open Scope nat_scope.
(* 1. the row tests with the lower floor take whatever the base's take, at every width *)
Section W.
Context {w:Width}.
Lemma up_odd k e U M X : lin3ya0_z_xe2_test.oddRowS k e U M X=true -> lin3ya3_z_xe2_test.oddRowS k e U M X=true.
Proof.
 unfold lin3ya0_z_xe2_test.oddRowS,lin3ya3_z_xe2_test.oddRowS. destruct (lin3ya0_z_xe2_test.over4E e U (U/2) X);[exact (fun H=>H)|].
 intro H. exfalso. do 4 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). discriminate H.
Qed.
Lemma up_rowT k X i U M kd e : lin3ya0_z_xe2_num.rowT k X i U M kd e=true -> lin3ya3_z_xe2_num.rowT k X i U M kd e=true.
Proof. destruct kd;[exact (fun H=>H)|exact (up_odd k e U M X)|exact (fun H=>H)]. Qed.
Lemma up_third k X U M kd e : lin3ya0_z_xe2_num.thirdT k X U M kd e=true -> lin3ya3_z_xe2_num.thirdT k X U M kd e=true.
Proof. destruct kd;[exact (fun H=>H)|exact (up_odd k e U M X)|exact (fun H=>H)]. Qed.
Lemma up_upT k X tb : forall us i M,lin3ya0_z_xe2_num.upT k X tb i M us=true -> lin3ya3_z_xe2_num.upT k X tb i M us=true.
Proof.
 induction us as [|(U & kd) us IH];intros i M H;[reflexivity|]. cbn [lin3ya0_z_xe2_num.upT] in H. apply both in H. destruct H as (A & B).
 cbn [lin3ya3_z_xe2_num.upT]. rewrite (up_rowT _ _ _ _ _ _ _ A). exact (IH _ _ B).
Qed.
End W.
Local Existing Instance w1024.
(* 2. pinch and fold *)
Lemma same_gone : @lin3ya3_z_xs4_reg.goneStop w1024=lin3xs4_reg.goneStop.
Proof. cbv beta delta [lin3ya3_z_xs4_reg.goneStop lin3xs4_reg.goneStop]. sw0. reflexivity. Qed.
Lemma same_pinch : @lin3ya3_z_xs4_reg.pinchStop w1024=lin3xs4_reg.pinchStop.
Proof. cbv beta delta [lin3ya3_z_xs4_reg.pinchStop lin3xs4_reg.pinchStop]. sw0. reflexivity. Qed.
Lemma same_fold : @lin3ya3_z_xs4_reg.foldStop w1024=lin3xs4_reg.foldStop.
Proof. cbv beta delta [lin3ya3_z_xs4_reg.foldStop lin3xs4_reg.foldStop]. sw0. reflexivity. Qed.
Lemma same_one : @lin3ya3_z_xs4_reg.oneStop w1024=lin3xs4_reg.oneStop.
Proof. cbv beta delta [lin3ya3_z_xs4_reg.oneStop lin3xs4_reg.oneStop]. lin3ya0_width.swap (@lin3ya3_z_xs4_reg.goneStop w1024) same_gone. lin3ya0_width.swap (@lin3ya3_z_xs4_reg.pinchStop w1024) same_pinch. lin3ya0_width.swap (@lin3ya3_z_xs4_reg.foldStop w1024) same_fold. sw0. reflexivity. Qed.
Lemma same_two : @lin3ya3_z_xs4_reg.twoStop w1024=lin3xs4_reg.twoStop.
Proof. cbv beta delta [lin3ya3_z_xs4_reg.twoStop lin3xs4_reg.twoStop]. sw0. reflexivity. Qed.
Lemma incl_sec k X F U kd : lin3xs4_reg.secT k X F U kd=true -> @lin3ya3_z_xs4_reg.secT w1024 k X F U kd=true.
Proof.
 destruct kd;cbn [lin3xs4_reg.secT lin3ya3_z_xs4_reg.secT];sw0;try exact (fun H=>H).
 intro H. destruct (lin3y03_level.oddF k X F U);[reflexivity|]. rewrite H. reflexivity.
Qed.
Lemma incl_tail k z X U2 f2 rows : lin3xs4_reg.tailT k z X U2 f2 rows=true -> @lin3ya3_z_xs4_reg.tailT w1024 k z X U2 f2 rows=true.
Proof.
 destruct rows as [|(U3 & k3) us];[discriminate|]. cbn [lin3xs4_reg.tailT lin3ya3_z_xs4_reg.tailT]. cbv zeta. intro H.
 apply both in H. destruct H as (H & D). apply both in H. destruct H as (H & C). apply both in H. destruct H as (A & B).
 rewrite <-lin3ya0_eq0.s_xe2_num_thirdT in B. rewrite <-lin3ya0_eq0.s_xe2_num_upT in D. apply up_third in B. apply up_upT in D.
 rewrite lin3ya0_eq0.s_w48_fast_table,lin3ya0_eq0.s_w48_fast_getE. rewrite A,B,C. exact D.
Qed.
Lemma same_row : @lin3ya3_z_exv_num.zeroRowS w1024=lin3exv_num.zeroRowS.
Proof. cbv beta delta [lin3ya3_z_exv_num.zeroRowS lin3exv_num.zeroRowS]. sw0. reflexivity. Qed.
(* the old row test holds the cap on the level; the new one compares the level with itself *)
Lemma incl_up k X tb z U4 us : lin3w48_fast.upF k X tb z U4 us=true -> @lin3ya0_z_w48_fast.upF w1024 k X tb z U4 us=true.
Proof. unfold lin3w48_fast.upF,lin3ya0_z_w48_fast.upF. sw0. intro H. apply both in H. destruct H as (_ & H). rewrite ?Z.leb_refl. exact H. Qed.
Lemma incl_rest k z X U2 U3 U4 us : lin3w48_fast.restF k z X U2 U3 U4 us=true -> @lin3ya0_z_w48_fast.restF w1024 k z X U2 U3 U4 us=true.
Proof.
 unfold lin3w48_fast.restF,lin3ya0_z_w48_fast.restF. cbv zeta. sw0. intro H. apply both in H. destruct H as (A & B). rewrite A. exact (incl_up _ _ _ _ _ _ B).
Qed.
Lemma incl_z2 k z X F U2 rows : lin3xu1_four.zeroT2M k z X F U2 rows=true -> @lin3ya3_z_xu1_four.zeroT2M w1024 k z X F U2 rows=true.
Proof.
 unfold lin3xu1_four.zeroT2M,lin3ya3_z_xu1_four.zeroT2M. cbv zeta. rewrite same_row. intro H. apply both in H. destruct H as (A & B). rewrite A. exact (incl_rest _ _ _ _ _ _ _ B).
Qed.
Lemma incl_zero k z X F t : lin3xu1_four.zeroPartM k z X F t=true -> @lin3ya3_z_xu1_four.zeroPartM w1024 k z X F t=true.
Proof.
 unfold lin3xu1_four.zeroPartM,lin3ya3_z_xu1_four.zeroPartM. sw0. intro H. apply both in H. destruct H as (A & B). rewrite A. exact (incl_z2 _ _ _ _ _ _ B).
Qed.
Lemma incl_head one k X r C F U kd : lin3xu1_four.headM one k X r C F U kd=true -> @lin3ya3_z_xu1_four.headM w1024 one k X r C F U kd=true.
Proof.
 unfold lin3xu1_four.headM,lin3ya3_z_xu1_four.headM,lin3xu1_four.occM,lin3ya3_z_xu1_four.occM,lin3xs4_reg.occOne,lin3ya3_z_xs4_reg.occOne,lin3xu1_four.occThreeM,lin3ya3_z_xu1_four.occThreeM. sw0.
 intro H. destruct (plainR r).
 - apply both in H. destruct H as (A & B). rewrite A. exact (incl_sec _ _ _ _ _ B).
 - destruct (C mod 4=?1)%Z.
   + apply both in H. destruct H as (A & B). rewrite (incl_sec _ _ _ _ _ A). exact B.
   + apply both in H. destruct H as (A & B). rewrite A. exact (incl_sec _ _ _ _ _ B).
Qed.
Theorem incl_parts n0 z o t : lin3xu1_four.partsM n0 z o t=true -> @lin3ya3_z_xu1_four.partsM w1024 n0 z o t=true.
Proof.
 unfold lin3xu1_four.partsM,lin3ya3_z_xu1_four.partsM. cbv zeta.
 destruct (snd (pTwo t));try exact (incl_zero _ _ _ _ _);intro H;apply both in H;destruct H as (A & B);rewrite (incl_head _ _ _ _ _ _ _ _ A);exact (incl_tail _ _ _ _ _ _ B).
Qed.
Lemma incl_num k z t : lin3xs4_reg.numT k z t=true -> numF k z t=true.
Proof. unfold lin3xs4_reg.numT,numF. intro H. do 2 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply both in H. destruct H as (H & _). rewrite H,A,A0. reflexivity. Qed.
(* any stop tests that contain the old ones *)
Theorem incl_with (one two:stopTest) n0 z t : lin3xs4_reg.numT (level (S n0)) z t=true -> forall o,lin3xu1_four.partsM n0 z o t=true -> one n0 (pS t) (pQ t)=o ->
 (if o then true else two n0 (pS t) (pQ t))=true -> prodG one two n0 z t=true.
Proof. intros N o P O S. unfold prodG. cbv zeta. rewrite (incl_num _ _ _ N),O,S. exact (incl_parts _ _ _ _ P). Qed.
Lemma incl_full : forall n0 (s:stopKind) Q,lin3xs8_prod.fullStop n0 Q=true -> @fullS w1024 n0 s Q=true.
Proof. intros n0 s Q. unfold lin3xs8_prod.fullStop,fullS,lin3xs8_test.fullT,lin3ya3_z_xs8_test.fullT. cbv zeta. sw0. exact (fun H=>H). Qed.
(* THE PRODUCT FORMS over one table type *)
Theorem incl_prodLevelM n0 z t : lin3xu1_four.prodLevelM n0 z t=true -> prodG oneAll twoAll n0 z t=true.
Proof.
 intro H. refine (@prod_keep w1024 (@lin3ya3_z_xs4_reg.oneStop w1024) (@lin3ya3_z_xs4_reg.twoStop w1024) oneAll twoAll n0 z t _ _ _).
 - intros s Q A. exact (orS_keep _ _ _ _ _ (orS_new _ _ _ _ _ A)).
 - intros s Q A. exact (orS_new _ _ _ _ _ A).
 - unfold lin3xu1_four.prodLevelM in H. cbv zeta in H. apply both in H. destruct H as (N & H). apply both in H. destruct H as (S & P). rewrite same_one,same_two.
   exact (incl_with lin3xs4_reg.oneStop lin3xs4_reg.twoStop n0 z t N _ P eq_refl S).
Qed.
Theorem incl_prodLevelT n0 z t : lin3xs4_reg.prodLevelT n0 z t=true -> prodG oneAll twoAll n0 z t=true.
Proof. intro H. exact (incl_prodLevelM _ _ _ (lin3xu1_four.keep_prod _ _ _ H)). Qed.
Theorem incl_prodFullT n0 z t : lin3xs8_prod.prodFullT n0 z t=true -> prodG oneAll twoAll n0 z t=true.
Proof.
 intro H. unfold lin3xs8_prod.prodFullT in H. apply both in H. destruct H as (N & H). apply both in H. destruct H as (S & P). apply lin3xu1_four.keep_parts in P.
 assert (O:oneAll n0 (pS t) (pQ t)=true). { apply orS_keep. apply orS_keep. exact (incl_full _ _ _ S). }
 exact (incl_with _ _ _ _ _ N _ P O eq_refl).
Qed.
(* over anyLevel: prodT itself *)
Theorem incl_prodAnyM n0 z t : lin3xu1_prod.prodAnyM n0 z t=true -> prodT n0 z t=true.
Proof. destruct t as [r|r|r];[exact (incl_prodLevelM n0 z _)|discriminate|exact (incl_prodLevelM n0 z _)]. Qed.
Theorem incl_prodAny n0 z t : lin3xs4_over.prodAny n0 z t=true -> prodT n0 z t=true.
Proof. intro H. exact (incl_prodAnyM _ _ _ (lin3xu1_prod.keep_prodAny _ _ _ H)). Qed.
(* prodFullT had no table type of its own over anyLevel; its tables are read by prodT through prodOf and prodOfU *)
Theorem incl_fullReg n0 z r : lin3xs8_prod.prodFullT n0 z (lin3xs4_over.prodOf r)=true -> prodT n0 z (Reg r)=true. Proof. exact (incl_prodFullT n0 z _). Qed.
Theorem incl_fullUni n0 z r : lin3xs8_prod.prodFullT n0 z (lin3xs4_over.prodOfU r)=true -> prodT n0 z (Uni r)=true. Proof. exact (incl_prodFullT n0 z _). Qed.
(* 3. the line.  The old rests hold the cap level N <= 1072000000 in classT: every accepted table is below it *)
Lemma cls N r : lin3ex6u_base.classT N r=true -> lin3xs6_z_ex6u_base.classT N r=true.
Proof. intro H. rewrite (lin3ya0_eq1.s_ex6u_base_classT N r (lin3xs6_caps.classL N r H)). exact H. Qed.
Lemma same_pass : @lin3ya3_z_xu1_pass.passM w1024=lin3xu1_pass.passM.
Proof.
 cbv beta delta [lin3ya3_z_xu1_pass.passM lin3ya3_z_xs4_line.passAny lin3ya3_z_xt6_lnum.threeAnyT lin3xu1_pass.passM lin3xs4_line.passAny lin3xt6_lnum.threeAnyT]. sw0. reflexivity.
Qed.
Lemma same_row32 N r : lin3xg2_dates.onRow (@lin3ya0_z_xk4_wide.rowsKF w1024) N r=lin3xg2_dates.onRow lin3xk4_wide.rowsKF N r.
Proof.
 transitivity (lin3xg2_dates.onRow (@lin3ya0_z_xk4_wide.rowsK w1024) N r);[exact (@lin3ya0_z_xk4_wide.onRow_K w1024 N r)|].
 transitivity (lin3xg2_dates.onRow lin3xk4_wide.rowsK N r);[|exact (eq_sym (lin3xk4_wide.onRow_K N r))]. sw0. reflexivity.
Qed.
Lemma incl_restF N r : lin3xs4_line.restF N r=true -> @lin3ya3_z_xs4_line.restF w1024 N r=true.
Proof.
 unfold lin3xs4_line.restF,lin3ya3_z_xs4_line.restF. intro H.
 assert (C:lin3ex6u_base.classT N r=true).
 { destruct (lin3xg2_level.baseG _ _ N _) eqn:E1.
   { unfold lin3xg2_level.baseG in E1. repeat (apply both in E1;let A:=fresh "A" in destruct E1 as (E1 & A);try exact A). }
   destruct (lin3xf3_olevel.headO N r &&& _) eqn:E2.
   { apply both in E2. destruct E2 as (E2 & _). unfold lin3xf3_olevel.headO in E2. repeat (apply both in E2;let A:=fresh "A" in destruct E2 as (E2 & A);try exact A). }
   destruct (lin3xf3_qlevel.headO N r &&& _) eqn:E3.
   { apply both in E3. destruct E3 as (E3 & _). unfold lin3xf3_qlevel.headO in E3. repeat (apply both in E3;let A:=fresh "A" in destruct E3 as (E3 & A);try exact A). }
   repeat (apply both in H;let A:=fresh "A" in destruct H as (H & A);try exact A). }
 refine (eq_trans _ H). clear H. unfold lin3xg2_level.baseG,lin3ya0_z_xg2_level.baseG,lin3xf3_olevel.headO,lin3ya0_z_xf3_olevel.headO,lin3xf3_qlevel.headO,lin3ya0_z_xf3_qlevel.headO. lin3ya0_width.swap (lin3xg2_dates.onRow (@lin3ya0_z_xk4_wide.rowsKF w1024) N (lin3xe1_wire.asPass r)) (same_row32 N (lin3xe1_wire.asPass r)). sw0.
 pose proof (cls N r C) as D. try change (lin3xs6_z_ex6u_base.classT N (lin3xe1_wire.asPass r)) with (lin3xs6_z_ex6u_base.classT N r). try change (lin3ex6u_base.classT N (lin3xe1_wire.asPass r)) with (lin3ex6u_base.classT N r). rewrite ?C,?D. reflexivity.
Qed.
(* THE LINE *)
Theorem incl_lineProdM N r : lin3xu1_pass.lineProdM N r=true -> lineT N (lin3xh0_line.Line r)=true.
Proof.
 intro H. rewrite <-lin3xu1_pass.line_prodM_eq in H. unfold lin3xu1_pass.lineProdMF in H. apply both in H. destruct H as (P & R).
 apply orL_new. change (@lin3ya3_z_xu1_pass.lineProdM w1024 N r=true). rewrite <-lin3ya3_z_xu1_pass.line_prodM_eq. unfold lin3ya3_z_xu1_pass.lineProdMF. rewrite same_pass,P. exact (incl_restF N r R).
Qed.
Theorem incl_lineProdT N r : lin3xs4_line.lineProdT N r=true -> lineT N (lin3xh0_line.Line r)=true.
Proof. intro H. exact (incl_lineProdM N r (lin3xu1_pass.keep_lineT N r H)). Qed.
Theorem incl_liftAll N r : lin3exeb_level.liftAll N r=true -> lineT N (lin3xh0_line.Line r)=true.
Proof.
 intro H. apply lift_in. rewrite <-lin3exeb_level.lift_all_eq in H. rewrite <-lin3ya0_z_exeb_level.lift_all_eq.
 assert (C:(Z.of_nat (level N)<=1072000000)%Z).
 { unfold lin3exeb_level.liftAllF in H. apply both in H. destruct H as (_ & H). do 3 (apply both in H;destruct H as (H & _)). apply both in H. exact (lin3xs6_caps.classL N r (proj2 H)). }
 rewrite (lin3ya0_eq1.s_exeb_level_liftAllF N r C). exact H.
Qed.
(* the old stop of liftZero is the merge band with the condition k mod 8=1; bandT has it without *)
Lemma stop_band N r : lin3ex6u_base.lS r=lin3ex6u_base.MergeLift -> lin3ex6u_base.stopT N r=true -> @lin3ya0_z_exeb_level.bandT w1024 (level N) (lin3ex6u_base.lQ r)=true.
Proof.
 intros E H. unfold lin3ex6u_base.stopT in H. rewrite E in H. unfold lin3w48_c_y01g_num.liftT in H. sw0. unfold lin3exeb_level.bandT.
 apply both in H. destruct H as (H & D). apply both in H. destruct H as (H & C). apply both in H. destruct H as (A & _). rewrite A,C. exact D.
Qed.
Theorem incl_liftZero N r : lin3exe_zero.liftZero N r=true -> lineT N (lin3xh0_line.Line r)=true.
Proof.
 intro H. rewrite <-lin3exe_zero.zero_eq in H.
 assert (P:(Z.of_nat (level N)<=1072000000)%Z /\ lin3ex6u_base.lS r=lin3ex6u_base.MergeLift /\ lin3ex6u_base.stopT N r=true).
 { unfold lin3exe_zero.liftZeroF in H. apply both in H. destruct H as (S & H). do 3 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (T & C).
   split;[exact (lin3xs6_caps.classL N r C)|split;[|exact S]]. unfold lin3exe_level.stepL in T. destruct (lin3ex6u_base.lS r);try discriminate T. reflexivity. }
 destruct P as (C & E & S). rewrite <-(lin3ya0_eq1.s_exe_zero_liftZeroF N r C) in H. rewrite lin3ya0_z_exe_zero.zero_eq in H. unfold lin3ya0_z_exe_zero.liftZero in H. apply both in H. destruct H as (_ & Z).
 apply orL_keep. unfold lineT1. cbn [lineG]. rewrite (stop_band N r E S). exact (orT_keep _ _ _ _ Z).
Qed.
(* its smaller neighbour with a non-empty row two (lin3exe) *)
Theorem incl_liftLine N r : lin3exe_level.liftLine N r=true -> lineT N (lin3xh0_line.Line r)=true.
Proof.
 intro H. apply incl_liftAll. unfold lin3exe_level.liftLine in H. apply both in H. destruct H as (S & B). unfold lin3exeb_level.liftAll. rewrite B.
 assert (E:lin3ex6u_base.lS r=lin3ex6u_base.MergeLift).
 { unfold lin3exe_level.liftBase in B. do 4 (apply both in B;destruct B as (B & _)). unfold lin3exe_level.stepL in B. destruct (lin3ex6u_base.lS r);try discriminate B. reflexivity. }
 pose proof (stop_band N r E S) as D. rewrite lin3ya0_eq0.s_exeb_level_bandT in D. rewrite D. reflexivity.
Qed.
(* the first liftAll (lin3xd3), over the old record type: through the conversion of lin3exe_keep *)
Import lin3exe_keep.
Theorem incl_liftAll_old N r : lin3xd3_level.liftAll N r=true -> lineT N (lin3xh0_line.Line (lin3exe_keep.conv r))=true.
Proof.
 intro H. apply incl_liftAll. unfold lin3xd3_level.liftAll,lin3x43_level.liftBase in H. repeat rewrite lin3y01h_cap.lazy_and in H. destruct H as (S0 & ((((A & B) & E) & F) & G)).
 destruct (table_keep _ _ (class_cap _ _ B) G) as (G1 & L). unfold lin3exeb_level.liftAll,lin3exe_level.liftBase. repeat rewrite lin3y01h_cap.lazy_and.
 exact (conj S0 (conj (conj (conj (conj (stepL_keep _ A) (class_keep _ _ B L)) (size_keep _ _ E)) (roots_old _ _ F)) G1)).
Qed.
