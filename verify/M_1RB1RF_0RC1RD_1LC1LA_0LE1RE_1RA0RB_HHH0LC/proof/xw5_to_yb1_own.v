(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e105_to_e707_train e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e246_to_h10_exit e259_to_i38_budget
 e272_to_h69_last e499_to_e512_hit e565_to_exv_law e679_to_e695_base e697_to_e698_second e697_to_h22_four e74_to_e196_spill e764_to_xy4_read
 e774_to_xf2_cut e83_to_e89_tokj ex6u_to_xb1_scan ex6u_to_xt1_lscan ex6u_to_xw8_marg exw_to_xz3_num i04_to_v06_grow i04_to_w08_occ i42_to_xy3_slot
 v18_to_w43_level x28_to_ya7_exit xu7_high_to_open.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw5_facts.
(* Numbers of the line's last turn, for every level 1 mod 4 from 9 up. A = 2^pK k, Q = lastTurnL k, y = measuredL k Q, w = 266864896 y (= 1021*256*1021
   y).
   turn_lineL : A <= 160 w, and 160 w < A one turn earlier.
   date_line : first_dateO true k <= Q.
   y_pos : 0 < y.
   kept_at_last : marker 0 of a root row is at most AP at date Q.
   fee_next : it is at most 64 p4 above the toll at date Q+1 when 5 w <= A. *)
Import lin3e83_law lin3e221_loop lin3h92_meter.
Local Open Scope Z_scope.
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
 { Local Transparent Yq. unfold Yq.
rewrite !p2_pow. change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50. change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
   change (Z.of_nat (5-2)) with 3. change (Z.of_nat (4-2)) with 2. change (2^50) with (16*2^46). change (1021^3) with (1021*1021^2). ring. }
 rewrite E. ring.
Qed.
Lemma yq_line k : (7<=k)%nat -> 0<Yq k 17 4.
Proof.
 intro K. pose proof (lin3w13_rootg.yq_pos k (PeanoNat.Nat.lt_le_incl _ _ K)) as P. pose proof (measured_eq k 0) as E. unfold lin3e699_pin.measured,measuredL in E. change (Z.of_nat (0+2)) with 2 in E.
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
 pose proof (ok_regular k _ K (proj2 (proj2 (lin3e699_bound.turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) _ H)) as T. rewrite (turn_stop k) in T. discriminate T.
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
 intro K. pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as A.
Local Transparent pK.
change (pK k) with (Z.of_nat (lin3e35_kap.P0K k)).
Local Opaque pK.
lia.
Qed.
(* one reading of zero_sharp in the measured integer *)
Lemma kept_by k q : (9<=k)%nat -> 2026*(266864896*measuredL k q)<=100*2^pK k -> mark0 k (S q)<=lin3e9_unit.AP (upk k).
Proof.
 intros K H. unfold mark0. apply (lin3x14_root.zero_sharp k (S q) ltac:(lia)).
 - rewrite lin3y01g_num.base_form,<-lin3y01g_num.scale_ok. apply Z.pow_le_mono_r;[reflexivity|]. pose proof (scale_nine k K). lia.
 - rewrite lin3y01g_num.base_form,<-lin3y01g_num.scale_ok. unfold lin3h98_mass.seedHi.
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
Theorem fee_next k : (9<=k)%nat -> 5*(266864896*Y k)<=2^pK k -> mark0 k (S (Q k))-lin3e227_upper.tollL (upk k)<=64*lin3e93_sweep.p4 (upk k).
Proof.
 intros K H. unfold mark0. apply (lin3xb4_cap.fee_capL k (Q k) ltac:(lia) (scale_nine k K)). rewrite measured_eq. pose proof (y_pos k ltac:(lia)) as P. revert H P. generalize (Y k) (2^pK k). clear. intros. lia.
Qed.
End lin3xw5_facts.

Module lin3yb1_own.
(* The line level's own numbers, k = level N = 1 mod 4, k >= 9.
   rootC k   : the root date, the first date whose root row does not fit (lin3h68_root.rootDateL true).
   rootM k   : the root's last call m, rootC = 4m+12+t; rootT k = t <= 3. The theorems own_* : for every such level, the opening, room and limit up to the root, the depth, C + 3 <= lastTurnL, and the sizes of all three endings, for CR = C or C+1. *)
Import lin3e221_loop.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation rootLimit := (@lin3h17_e546_gate.rootLimit true).
Definition rootC (k:nat) : nat := lin3h68_root.rootDateL true k.
Definition rootM (k:nat) : nat := (rootC k-12)/4.
Definition rootT (k:nat) : nat := (rootC k-12) mod 4.
Local Opaque lin3h68_root.rootDateL lin3e671_law.rootDate lastTurnL lin3e699_guard.lastTurn P0K.
Theorem own_over k : 7<=k -> lin3h68_root.firstOverL true k (rootC k).
Proof. exact (lin3h68_root.root_dateL true k). Qed.
Section Own.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation Q := (lastTurnL (level n)).
Local Notation F := (4^(5+z)).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Lemma own_big : 2*(8*k+64)<=C.
Proof. pose proof (lin3x05_shape.root_big n z Kz). pose proof (lin3h68_root.date_window true k ltac:(lia)). unfold rootC. lia. Qed.
Theorem own_date : C=lin3x03_mid.cutDate m (rootT k) /\ rootT k<=3.
Proof.
 pose proof own_big as B. unfold rootT,rootM,lin3x03_mid.cutDate. pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma own_eq : C=4*m+12+rootT k. Proof. pose proof (proj1 own_date) as E. unfold lin3x03_mid.cutDate in E. lia. Qed.
Lemma own_depth : k<=16*m+43. Proof. pose proof own_big. pose proof own_eq. pose proof (proj2 own_date). lia. Qed.
(* sizes in F = 4^(k-2): root 3.31 .. 3.32, last turn 3.40 .. 3.42 *)
Lemma own_band : 331*F<=100*C /\ 100*C<=332*F+100 /\ 340*F<=100*Q /\ 861*Q<=2944*F /\ 3*P0K k+11=368*F /\ 1024*(z+1)<=F.
Proof.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4.
 pose proof (lin3v06_coarse.level_system n z Kz) as (P1 & P2 & _). cbv zeta in P1,P2.
 pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. fold C in W. pose proof (lin3xw5_facts.past_regular k ltac:(lia)) as L.
 pose proof (lin3v20_room.last_small k ltac:(lia)) as S. change (lin3e83_law.pK k) with (Z.of_nat (P0K k)) in S.
 revert D1 D2 D3 P1 P2 W L S. generalize (lin3e671_law.rootDate k) (lin3e699_guard.lastTurn k) F (P0K k) Q C. clear. intros. lia.
Qed.
Lemma own_early : C+3<=Q.
Proof. pose proof (lin3xv1_margin.root_margin10 k ltac:(lia)). pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. fold C in W. pose proof (lin3xw5_facts.past_regular k ltac:(lia)). lia. Qed.
Theorem own_open : lin3ex6_open.openReady k.
Proof. clear Kz. intros _ M. exact (lin3xu7_open.open_line k ltac:(lia) M). Qed.
Hypothesis K41 : k mod 4=1.
Theorem own_room q : q<=C -> lin3h05_origin.roomAtO true n q.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & _ & B5 & B6). pose proof own_early as E. pose proof (lin3v20_room.line_room n K41 K9) as R1. cbv zeta in R1. destruct R1 as (R1 & _).
 apply lin3h18_room.exact_roomO;[(clear - K9;lia)| |(clear - E H R1;lia)]. change (lin3e83_law.pK k) with (Z.of_nat (P0K k)). revert B2 B5 B6 H Kz. generalize F (P0K k) C k. clear. intros. lia.
Qed.
Theorem own_limit q : q<C -> rootLimit k q.
Proof. exact (proj1 (own_over k ltac:(lia)) q). Qed.
(* the count of turns left, e = 0 at the last turn, 2 after a late one *)
Lemma own_turns e : e<=2 -> let u:=lin3h94_tail.turnsLeftO true (S n) (18+e+4*Q) in 160*F<=100*u /\ 100*u<=180*F /\ 1530*F<=100*u+400*Q.
Proof.
 intros E u. pose proof own_band as (_ & _ & B3 & B4 & _ & B6). pose proof (lin3w10_size.cntO_bounds (S n)) as Cn.
 replace (S n+2) with (S (5+z)) in Cn by (unfold level in Kz;lia). rewrite Nat.pow_succ_r' in Cn.
 assert (En:n=z+3 /\ 2<=z) by (unfold level in Kz;unfold level in K9;(clear - K9 Kz;lia)).
 pose proof (lin3y01g_num.turns_at n (18+e+4*Q)) as T. fold u in T.
 clearbody u. revert Cn T B3 B4 B6 E En. generalize (lin3e137_cnt.cntA (S n) true) F Q. clear. intros c F Q Cn T B3 B4 B6 E En.
 specialize (T ltac:(lia)). clear - B3 B4 B6 Cn E En T;lia.
Qed.
Theorem own_full CR : C<=CR<=S C -> lin3x31_line.sizesFull n z CR.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & B4 & B5 & B6). pose proof own_early as E. pose proof (own_turns 0 ltac:(lia)) as T. cbv zeta in T.
 assert (Ep:S (S (lin3h05_origin.pairsO true Q))=18+0+4*Q) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];(clear;lia)).
 unfold lin3x31_line.sizesFull. rewrite Ep. revert B2 B4 B5 B6 E T H. generalize (lin3h94_tail.turnsLeftO true (S n) (18+0+4*Q)) F (P0K k) Q C. clear. intros. clear - B2 B4 B5 B6 E H0 T;lia.
Qed.
Theorem own_lift CR : C<=CR<=S C -> lin3x14_line.sizesLift n z CR.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & B4 & B5 & B6). pose proof own_early as E. pose proof (own_turns 2 ltac:(lia)) as T. cbv zeta in T.
 assert (Ep:S (S (S (S (lin3h05_origin.pairsO true Q))))=18+2+4*Q) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];lia).
 pose proof own_big as B. unfold lin3x14_line.sizesLift. rewrite Ep. revert B B2 B4 B5 B6 E T H. generalize (lin3h94_tail.turnsLeftO true (S n) (18+2+4*Q)) F (P0K k) Q C. clear. intros. lia.
Qed.
End Own.
End lin3yb1_own.
