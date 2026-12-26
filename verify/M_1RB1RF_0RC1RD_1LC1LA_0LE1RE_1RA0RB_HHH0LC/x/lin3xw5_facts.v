(* lin3xw5_facts (stage lin3xw5, by hand): NUMBERS OF THE LINE'S LAST TURN, for every level 1 mod 4 from 9 up, no test, no level cap, no number width.
   A = 2^pK k, Q = lastTurnL k, y = measuredL k Q, w = 266864896 y (= 1021*256*1021 y).
   turn_lineL     : A <= 160 w, and 160 w < A one turn earlier.
   date_line      : first_dateO true k <= Q.      y_pos : 0 < y.
   kept_at_last   : marker 0 of a root row is at most AP at date Q (kept at the last turn): the premise zeroT0 of the pass rests is a theorem.
   kept_next      : the same at date Q+1 when 20.01 w <= A.      toll_next : at least the toll at Q+1 when 1000 A <= 14999 w.      fee_next : at most 64 p4 above the toll when 5 w <= A.
   Not a statement that the machine never halts. *)
From Coq Require Import Arith Lia ZArith.
From L3 Require lin3e368_origin lin3e707_token lin3e695_base lin3e671_law lin3e573_order lin3e659_bound lin3h70_root lin3e9_unit lin3e223_place lin3e227_upper lin3e93_sweep lin3e257_measured lin3h15_e504_hist lin3h05_origin lin3h17_e546_gate lin3e35_kap lin3e697_power.
From L3 Require lin3e699_guard lin3e699_bound lin3e699_pin lin3i38_budget lin3x05_shape lin3xv1_date lin3xb4_cap lin3x14_root lin3h98_mass lin3h78_sharp lin3i20_start lin3w13_rootg lin3e27_geo lin3e653_find lin3w48_c_y01g_num.
From L3 Require Import lin3e83_law lin3e221_loop lin3h92_meter.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation Q k := (lastTurnL k).
Local Notation Y k := (measuredL k (lastTurnL k)).
Local Notation lam2 := lin3e27_geo.lam2.
Local Notation upk k := (lin3e223_place.upperP k).
(* price of marker 0 of a root row at a date, on the line *)
Definition mark0 (k u:nat) : Z := lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) u 0.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL lin3e699_guard.lastTurn lin3e671_law.rootDate.
Lemma measured_eq k q : lin3e699_pin.measured k q=16336*measuredL k q.
Proof.
 unfold lin3e699_pin.measured,measuredL. assert (E:Yq k 20 5=16336*Yq k 17 4).
 { Local Transparent Yq. unfold Yq. Local Opaque Yq. rewrite !p2_pow. change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50. change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
   change (Z.of_nat (5-2)) with 3. change (Z.of_nat (4-2)) with 2. change (2^50) with (16*2^46). change (1021^3) with (1021*1021^2). ring. }
 rewrite E. ring.
Qed.
Lemma yq_line k : (7<=k)%nat -> 0<Yq k 17 4.
Proof.
 intro K. pose proof (lin3w13_rootg.yq_pos k K) as P. pose proof (measured_eq k 0) as E. unfold lin3e699_pin.measured,measuredL in E. change (Z.of_nat (0+2)) with 2 in E.
 assert (L:0<lam2^2) by (vm_compute;reflexivity). apply (Z.mul_pos_cancel_r _ (lam2^2) L). rewrite Z.mul_assoc in E.
 apply (Z.mul_pos_cancel_l 16336 _ eq_refl). rewrite Z.mul_assoc,<-E. apply Z.mul_pos_pos;assumption.
Qed.
Lemma meas_pos k q : (7<=k)%nat -> 0<measuredL k q.
Proof. intro K. unfold measuredL. apply Z.mul_pos_pos;[exact (yq_line k K)|]. apply Z.pow_pos_nonneg;[reflexivity|lia]. Qed.
Lemma y_pos k : (7<=k)%nat -> 0<Y k.
Proof. exact (meas_pos k _). Qed.
Lemma scale_pos k : 0<2^pK k.
Proof. exact (lin3xv1_date.pow_pos k). Qed.
Lemma ok_regular k q : (7<=k)%nat -> lin3e699_guard.turnsOK k q=true -> turnsOKL k q=true.
Proof.
 intros K H. unfold lin3e699_guard.turnsOK in H. unfold turnsOKL. apply Z.ltb_lt in H. apply Z.ltb_lt.
 pose proof (measured_eq k q) as E. pose proof (meas_pos k q K) as P. unfold lin3e699_pin.measured in E.
 unfold lin3e699_guard.charge in H. unfold chargeL.
 replace (160*1021*256*1021*Yq k 20 5*lam2^Z.of_nat (q+2)) with (160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (q+2))) in H by ring. rewrite E in H. lia.
Qed.
Local Transparent lastTurnL.
Lemma boundL k : (lastTurnL k<=lin3e35_kap.P0K k)%nat /\ (lastTurnL k=lin3e35_kap.P0K k \/ turnsOKL k (lastTurnL k)=false) /\ forall i,(i<lastTurnL k)%nat -> turnsOKL k i=true.
Proof. exact (lin3e653_find.boundary_spec (turnsOKL k) (lin3e35_kap.P0K k)). Qed.
Local Opaque lastTurnL.
Lemma turn_stop k : turnsOKL k (Q k)=false.
Proof.
 destruct (boundL k) as (_ & [E|E] & _);[|exact E]. destruct (turnsOKL k (Q k)) eqn:T;[|reflexivity]. pose proof (lin3i38_budget.charge_lateL _ _ T). lia.
Qed.
Lemma past_regular k : (7<=k)%nat -> (lin3e699_guard.lastTurn k<=Q k)%nat.
Proof.
 intro K. destruct (Nat.le_gt_cases (lin3e699_guard.lastTurn k) (Q k)) as [H|H];[exact H|exfalso].
 pose proof (ok_regular k _ K (proj2 (proj2 (lin3e699_bound.turn_spec k K)) _ H)) as T. rewrite (turn_stop k) in T. discriminate T.
Qed.
(* the last turn is late: Q > 2(8k+64) *)
Lemma turn_late k : (8<=k)%nat -> (2*(8*k+64)<Q k)%nat.
Proof.
 intro K. assert (E:level (k-7+3)=(k-7+7)%nat) by (unfold level;lia). pose proof (lin3x05_shape.root_big _ _ E) as B. replace (level (k-7+3)) with k in B by (unfold level;lia).
 pose proof (lin3xv1_date.root_before_stop k ltac:(lia)). pose proof (past_regular k ltac:(lia)). lia.
Qed.
Theorem date_line k : (8<=k)%nat -> (lin3h05_origin.first_dateO true k<=Q k)%nat.
Proof. intro K. pose proof (turn_late k K) as L. apply lin3h05_origin.correct_dateO. cbn [lin3e368_origin.origin]. left. lia. Qed.
Theorem turn_lineL k : (8<=k)%nat -> 2^pK k<=160*(266864896*Y k) /\ 160*(266864896*measuredL k (Q k-1))<2^pK k.
Proof.
 intro K. split.
 - pose proof (turn_stop k) as T. unfold turnsOKL,chargeL in T. apply Z.ltb_ge in T. revert T. generalize (Y k). intros. lia.
 - pose proof (turn_late k K) as L. pose proof (proj2 (proj2 (boundL k)) (Q k-1)%nat ltac:(lia)) as T. unfold turnsOKL,chargeL in T. apply Z.ltb_lt in T. revert T. generalize (measuredL k (Q k-1)). intros. lia.
Qed.
Lemma scale_nine k : (9<=k)%nat -> 64<=pK k.
Proof.
 intro K. pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as A. Local Transparent pK. change (pK k) with (Z.of_nat (lin3e35_kap.P0K k)). Local Opaque pK. lia.
Qed.
(* one reading of zero_sharp in the measured integer *)
Lemma kept_by k q : (9<=k)%nat -> 2026*(266864896*measuredL k q)<=100*2^pK k -> mark0 k (S q)<=lin3e9_unit.AP (upk k).
Proof.
 intros K H. unfold mark0. apply (lin3x14_root.zero_sharp k (S q) ltac:(lia)).
 - rewrite lin3w48_c_y01g_num.base_form,<-lin3w48_c_y01g_num.scale_ok. apply Z.pow_le_mono_r;[reflexivity|]. pose proof (scale_nine k K). lia.
 - rewrite lin3w48_c_y01g_num.base_form,<-lin3w48_c_y01g_num.scale_ok. unfold lin3h98_mass.seedHi.
   pose proof (measured_eq k q) as E. unfold lin3e699_pin.measured in E.
   replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in E by lia. rewrite Z.pow_succ_r in E by lia.
   pose proof (meas_pos k q ltac:(lia)) as P.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   apply (Z.mul_le_mono_pos_l _ _ lam2 L0).
   replace (lam2*(lam2^Z.of_nat (S q)*(lin3h78_sharp.mHi*(17*Yq k 20 5*9601)))) with ((lin3h78_sharp.mHi*17*9601)*(Yq k 20 5*(lam2*lam2^Z.of_nat (S q)))) by ring. rewrite E.
   assert (N:100*(lin3h78_sharp.mHi*17*9601*16336)<=(lam2*(lam2-1)*8283750*16336)*(2026*266864896)) by (vm_compute;discriminate).
   replace (lam2*((lam2-1)*8283750*16336*2^pK k)) with ((lam2*(lam2-1)*8283750*16336)*2^pK k) by ring.
   replace (lin3h78_sharp.mHi*17*9601*(16336*measuredL k q)) with (lin3h78_sharp.mHi*17*9601*16336*measuredL k q) by ring.
   set (c1:=lin3h78_sharp.mHi*17*9601*16336) in *. set (c2:=lam2*(lam2-1)*8283750*16336) in *.
   assert (C2:0<=c2) by (vm_compute;discriminate). clearbody c1 c2. clear E.
   set (y:=measuredL k q) in *. set (a:=2^pK k) in *. clearbody y a.
   apply (Z.mul_le_mono_pos_l _ _ 100 eq_refl).
   apply (Z.le_trans _ (c2*(2026*266864896)*y)).
   + replace (100*(c1*y)) with ((100*c1)*y) by ring. apply Z.mul_le_mono_nonneg_r;[lia|exact N].
   + replace (c2*(2026*266864896)*y) with (c2*(2026*(266864896*y))) by ring. replace (100*(c2*a)) with (c2*(100*a)) by ring. apply Z.mul_le_mono_nonneg_l;[exact C2|exact H].
Qed.
Theorem kept_at_last k : (9<=k)%nat -> mark0 k (Q k)<=lin3e9_unit.AP (upk k).
Proof.
 intro K. pose proof (turn_late k ltac:(lia)) as L. pose proof (proj2 (turn_lineL k ltac:(lia))) as B.
 pose proof (kept_by k (Q k-1)%nat K) as H. replace (S (Q k-1)) with (Q k) in H by lia. apply H. pose proof (meas_pos k (Q k-1) ltac:(lia)) as P. pose proof (scale_pos k) as A.
 revert B P A. generalize (measuredL k (Q k-1)) (2^pK k). clear. intros. lia.
Qed.
Theorem kept_next k : (9<=k)%nat -> 2026*(266864896*Y k)<=100*2^pK k -> mark0 k (S (Q k))<=lin3e9_unit.AP (upk k).
Proof. exact (kept_by k (Q k)). Qed.
Theorem toll_next k : (9<=k)%nat -> 1000*2^pK k<=14999*(266864896*Y k) -> lin3e227_upper.tollL (upk k)<=mark0 k (S (Q k)).
Proof.
 intros K H. unfold mark0. apply (lin3xb4_cap.toll_zeroL k (Q k) ltac:(lia) (scale_nine k K)). rewrite measured_eq.
 assert (N:(lam2*lam2*2^37)*(14999*266864896)<=1000*(3*lin3i20_start.cL20*4096)) by (vm_compute;discriminate).
 replace (lam2*lam2*2^37*16336*2^pK k) with (16336*((lam2*lam2*2^37)*2^pK k)) by ring.
 replace (3*lin3i20_start.cL20*4096*(16336*Y k)) with (16336*((3*lin3i20_start.cL20*4096)*Y k)) by ring.
 apply Z.mul_le_mono_nonneg_l;[discriminate|]. pose proof (y_pos k ltac:(lia)) as P.
 assert (C2:0<=lam2*lam2*2^37) by (vm_compute;discriminate).
 set (c1:=lam2*lam2*2^37) in *. set (c2:=3*lin3i20_start.cL20*4096) in *. clearbody c1 c2. revert H P. generalize (Y k) (2^pK k). intros y a H P.
 apply (Z.mul_le_mono_pos_l _ _ 1000 eq_refl). apply (Z.le_trans _ (c1*(14999*266864896)*y)).
 - replace (1000*(c1*a)) with (c1*(1000*a)) by ring. replace (c1*(14999*266864896)*y) with (c1*(14999*(266864896*y))) by ring. apply Z.mul_le_mono_nonneg_l;assumption.
 - replace (1000*(c2*y)) with ((1000*c2)*y) by ring. apply Z.mul_le_mono_nonneg_r;[lia|exact N].
Qed.
Theorem fee_next k : (9<=k)%nat -> 5*(266864896*Y k)<=2^pK k -> mark0 k (S (Q k))-lin3e227_upper.tollL (upk k)<=64*lin3e93_sweep.p4 (upk k).
Proof.
 intros K H. unfold mark0. apply (lin3xb4_cap.fee_capL k (Q k) ltac:(lia) (scale_nine k K)). rewrite measured_eq. pose proof (y_pos k ltac:(lia)) as P. revert H P. generalize (Y k) (2^pK k). clear. intros. lia.
Qed.
