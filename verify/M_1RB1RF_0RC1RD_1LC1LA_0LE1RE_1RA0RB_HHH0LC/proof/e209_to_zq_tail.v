(* 8 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen d18_to_d26_hand e112_to_e216_room e121_to_e202_path e122_to_i44_rear e131_to_f79_base
 e134_to_i06_rear e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent e203_force_to_force
 e210_to_e690_price e21_to_e196_balance e22_to_e57_ev e270_to_e615_leaf e35_to_e702_origin e52_to_e52_e2 e53_to_e231_rear e56_to_e84_odd
 e59_to_f07_parent e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e93_to_e191_boundary f02_to_f02_last
 f10_to_f10_stage.
From L3 Require lin3e742_level lin3f40_pay.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e209_five.
Import lin3e35_kap lin3e17_any lin3e93_sweep lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e209_supply.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma budgetV n y : (p4 (S (sizeV (t0 n)))<=Z.of_nat y)%Z ->
  (4*power (tsize (P0K (S (S n)+2)))<=Z.of_nat y)%Z.
Proof.
 intro H. eapply Z.le_trans;[|exact H].
 unfold power. rewrite <-p4S, p4_eq. apply Z.pow_le_mono_r;[lia|].
 destruct (sizes n) as (A & B & _). unfold tsize,sizeV,wide in *. lia.
Qed.
End lin3e209_five.

Module lin3h03_start.
Import lin3r_rules lin3r_round lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind
 lin3e137_cnt lin3e17_any lin3e107_cfold lin3e136_gap lin3e196_short lin3e196_born lin3e17_val lin3c3_marker lin3c9_glue lin3e197_span
 lin3e204_room lin3e204_end lin3e205_pair lin3e356_parent lin3e209_five lin3e359_cross lin3e197_bounds lin3e197_dash
 lin3e72_ind lin3e91_irr lin3e112_cls lin3e200_gap lin3e200_size lin3e112_join lin3e201_law lin3e201_apply lin3e202_path
 lin3e203_ret lin3e203_force lin3e203_parent lin3e209_supply lin3e216_room lin3e328_base lin3e360_open lin3e93_sweep
 lin3e216_gap lin3e213_pair lin3e216_five.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma irr_residual m :
 lin3e205_pair.residual m true (Lres m)=from_index m 5.
Proof.
 unfold lin3e205_pair.residual,from_index.
 replace (cntA m false-5) with (cntA m true-4) by (rewrite (irr_less m);lia).
 reflexivity.
Qed.
(* The two descents supply the gaps of the two rear trains. *)
Definition irr_started n g r src :=
 let ka:=S (S n)+2 in let t:=sizeV (t0 n) in
 exists a h v, (Z.of_nat g-24*p4 t<=Z.of_nat h<=Z.of_nat g)%Z /\
 (p4 (countT ka)<=Z.of_nat a<=p4 (height ka))%Z /\
 (p4 (S (countT ka))<=Z.of_nat v<=3*p4 (S (countT ka)))%Z /\
 src -[tm]->+ lin3w_wipe.CHr (from_index (S n) 5) [2;v] [Tp]
   (end_train (countT ka) a (mk6 *> end_train t h r)).
Theorem irr_start n gd g r : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n)) (dtsN (S (qE n))) ->
 needed (t0 n)<=g -> roomV (t0 n) g ->
 irr_started n g r (DthAt (S n) true gd (at_B n g r)).
Proof.
 intros E D F G. set (ka:=S (S n)+2).
 destruct (exit_base (S n) true) as (Y & j & c & x & W & t & J & T).
 pose proof J as ((_ & _ & _ & _ & M) & Xd & Sp).
 pose proof (enabled ka 1 c ltac:(unfold ka;lia) ltac:(unfold i0K;lia) M) as P.
 pose proof (large_drop _ _ _ P Xd) as X2.
 pose proof (T gd (at_B n g r)) as U. set (L:=Lres (S n)) in *.
 destruct (sizes n) as (H0 & Sz0 & Q).
 set (l:=resN L (List.map (lin3e78_old.chk (S (S n)+2)) (seq 3 (cntA (S n) true-2)))).
 set (topL := ls (ls l (frame Y++[0;3+j])) [2;x]).
 destruct (irregular_run n gd g _ W t topL r E D P Sp F G) as (h & y & Hg & (YF & YU) & S1).
 set (rear:=end_train (sizeV (t0 n)) h r).
 assert (Y2:2<=y).
 { pose proof (p4_Lp (sizeV (t0 n))) as A.
   pose proof (lin3c1_entry.Lp_ge5 (sizeV (t0 n)) ltac:(unfold sizeV;lia)) as B. lia. }
 assert (F0:far_enough (S (S n)+2) y).
 { apply far_large with (sizeV (t0 n)); [|exact YF].
   unfold wide in Sz0. unfold PbK,sizeV. lia. }
 assert (K4:4<=ka) by (unfold ka;lia).
 pose proof (first_four ka K4) as J3.
 destruct (lin3e204_room.room ka 1 c x ltac:(lia) ltac:(unfold i0K;lia) M Xd)
   as (_ & _ & Vpos & X0).
 assert (Xb:(0<=backI (PbK ka) (atV ka 1) x)%Z).
 { pose proof (lin3e213_train.four_pos (P0K ka)). lia. }
 assert (Run0:DthAt (S n) true gd (at_B n g r) -[tm]->+
   resume l (frame Y) (3+j) x y rear).
 { eapply progress_evstep_trans;[exact U|].
   eapply evstep_trans;[exact S1|].
   unfold topL. rewrite lin3d27_death.CHr_ls,lin3d27_death.CHr_ls.
   exact (lin3w_wipe.resume_parent l (3+j) (frame Y) [2;y;2;x] [Tp] rear
     ltac:(clear - X2 Y2;repeat constructor;lia) (frame_safe Y) eq_refl). }
 destruct (parent_sum ka 1 Y j c x W t y ltac:(lia) ltac:(unfold i0K;lia) J F0 l
   rear)
   as (u0 & Ub & Ul & T0).
 destruct (bounded_drop ka 1 x y u0 ltac:(lia) J3 Vpos Xb (budgetV n y YF)
   (conj Ul Ub) (residual (S n) true L) rear)
   as (v & a & RepW & Lo & Hi & ZT).
 pose proof (proj2 (proj2 (scale_room n))) as Room.
 change (3*p4 (S (sizeV (t0 n)))<=p4 (height ka))%Z in Room.
 unfold irr_started. cbv zeta. fold ka.
 exists a,h,v. split;[exact Hg|].
 split;[split;[exact Lo|lia]|]. split;[exact RepW|].
 rewrite <- irr_residual.
 eapply progress_trans;[eapply progress_evstep_trans;[exact Run0|exact T0]|].
 unfold dead. unfold ka,l. rewrite (lin3e205_pair.next (S n) true). exact ZT.
Qed.
End lin3h03_start.

Module lin3f77_gap.
Import lin3k_phi lin3e93_sweep lin3e107_cfold lin3e112_cls lin3e112_join lin3e121_ind lin3e91_chain lin3e714_reserve lin3f07_parent lin3f07_class
 lin3f10_guard.
Local Open Scope Z_scope.
Lemma p4_pos q : 0 < p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
Lemma p4_next q : p4 (S q) = 4 * p4 q.
Proof. rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma endGap_high r X kd hd y b st :
  rOK r -> 0 <= X -> lin3e714_reserve.margin r X kd hd y b st -> endGap st <= 8 * p4 y.
Proof.
 intros R HX F. destruct (lin3xs6_rel.margin_window r X kd hd y b st (proj1 R) HX F)
   as (Hd & I & -> & _ & _ & Win & _).
 pose proof (p4_next y). pose proof (p4_pos y).
 destruct Hd,kd;cbn [endGap lin3e136_frz.freeze_count isV lin3e136_gap.tofs];lia.
Qed.
Definition entryK (m : nat) : Z :=
   Z.of_nat (2 + clS (scE m) (WcE m) + GE m) - 3 + kEB m
  - 21 - 8 * Z.of_nat (Lp (qE m)) - 4 * Z.of_nat (qE m) - costL m.
Local Opaque Z.of_nat N.of_nat lin3e93_sweep.p4.
Lemma gap_split m len st :
  ggR m len st - costL m
  = Z.of_nat len + endGap st + entryK m.
Proof.
  unfold ggR, entryK. cbv zeta. rewrite Nat2Z.inj_add. ring.
Qed.
Local Transparent Z.of_nat N.of_nat lin3e93_sweep.p4.
End lin3f77_gap.

Module lin3f81_top.
Import List lin3f10_guard lin3e714_reserve lin3e93_sweep lin3f40_pay lin3f77_gap.
Local Opaque lin3e93_sweep.p4.
Lemma p4_mono a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_nine y : (p4 (y+9)=262144*p4 y)%Z.
Proof. replace (y+9) with (S (S (S (S (S (S (S (S (S y))))))))) by lia. rewrite !p4_next. lia. Qed.
Lemma len_between s e len W G r X kd hd y b :
 lin3e93_sweep.Rep s W G -> lin3f79_pot.Law s len e -> rOK r -> (0<=X)%Z -> margin r X kd hd y b e ->
 (Z.of_nat len<=p4 (y+9))%Z.
Proof.
 intros HR L R HX M. destruct (lin3xs6_rel.margin_window r X kd hd y b e (proj1 R) HX M)
   as (H1 & I1 & -> & _ & HH & Win & _).
 destruct s as [[[k0 H0] q0] I0].
 destruct (lin3f79_pot.rep_up _ _ _ _ _ _ HR) as [_ UP].
 pose proof (lin3f79_pot.phi_ge (k0,H0,q0,I0)) as PG. cbn [lin3f79_pot.szS] in PG.
 pose proof (lin3f79_pot.phi_le kd H1 y I1 HH) as PL. unfold lin3f79_pot.Law in L. cbn [lin3f79_pot.ivS] in L.
 pose proof (p4_pos q0). pose proof (p4_pos y). rewrite p4_nine. lia.
Qed.
End lin3f81_top.

Module lin3h21_entry.
Import lin3b1_jump lin3e82_word lin3e93_sweep lin3e107_cfold lin3e112_cls lin3e112_join lin3e121_ind lin3e91_chain lin3f77_gap lin3e35_kap lin3e36_res.
Local Open Scope Z_scope.
Definition hBound (ka:nat) : Z :=
 2^(4*Z.of_nat (P0K ka)+9)+3*2^(Z.of_nat (P0K ka)+3)+64*4^Z.of_nat ka+19.
Lemma hOf_upper ka nn : lin3e109_cst.hOf ka nn<=hBound ka.
Proof.
 unfold lin3e109_cst.hOf,hBound. set (i := (i0K ka + (nn - 2))%nat).
 assert (E : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (2 - 2)) by (unfold i, i0K; lia).
 pose proof (lin3e105_model.tokJ_linear ka i 2 E) as T.
 rewrite !lin3e83_law.p2_pow in T. unfold lin3e83_law.pK, lin3e83_law.uK in T.
 assert (B : 0 <= (5 * lin3e83_law.Bq ka - 1) * lin3e83_law.Yq ka i 2).
 { apply Z.mul_nonneg_nonneg; [pose proof (lin3e89_tokj.Bq_pos ka)|destruct (lin3e105_model.Yq_shape ka i 2 E) as (z & Y & Z)]; lia. }
 lia.
Qed.
Theorem entryK_upper m : Nat.even m=false ->
 entryK m<=hBound (S m+2)+29*Z.of_nat (qE m)+60.
Proof.
 intro Em. unfold entryK.
 destruct (eb_seq m Em) as (Q1 & _ & _ & Q4 & _ & _ & Q7 & _). cbv zeta in Q1,Q4,Q7.
 pose proof (costL_pos m Em) as Cp.
 pose proof (hOf_upper (S m+2) (nnE m)) as Hu.
 pose proof (lin3e112_cls.SW_le (qE m)) as Sw.
 assert (Cl:(clS (scE m) (WcE m)<=9*qE m+20)%nat).
 { cbn [clS]. rewrite lin3e136_gap.cl_P by (discriminate || reflexivity).
   pose proof (lin3e35_cst.cellsW_le (WcE m)) as Cw. rewrite lin3s7_blk.blkN_length in *. cbn [lin3e82_word.hc].
   assert (T:(tlen (kT K1)<=8)%nat) by (cbn;lia). clear - Cw T. lia. }
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (qE m)) ltac:(lia) ltac:(lia)) as Dp.
 clear - Q1 Q4 Q7 Cp Hu Sw Cl Dp. lia.
Qed.
End lin3h21_entry.

Module lin3v22_cap.
(* The lower bound for a paid end already gives four spare powers of four. *)
Import lin3e35_kap lin3e112_cls lin3e221_loop lin3e93_sweep lin3f77_gap lin3f81_top lin3h21_entry.
Lemma entry_fit m y : Nat.even m=false -> qE m+4<=y ->
 (entryK m<=p4 y)%Z.
Proof.
 intros Ev Y. destruct m as [|n];[exact (False_rect _ (Bool.diff_true_false Ev))|]. pose proof (entryK_upper (S n) Ev) as H.
 replace (S (S n)+2) with (level n) in H by (unfold level;lia).
 pose proof (lin3e742_level.next_qE n) as QE.
 pose proof (lin3e92_crossz.pK_big (level n) ltac:(unfold level;lia)) as R. unfold lin3e83_law.pK in R.
 refine (Z.le_trans _ _ _ H (Z.le_trans _ _ _ _ (p4_mono _ _ Y))).
 unfold hBound. rewrite p4_eq,(Nat2Z.inj_add (qE (S n)) 4),(Z.pow_add_r 4) by lia.
 set (q:=Z.of_nat (qE (S n))).
 assert (A:(2^(4*Z.of_nat (P0K (level n))+9)<=4^q)%Z).
 { change 4%Z with (2^2)%Z at 2. rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (B:(2^(Z.of_nat (P0K (level n))+3)<=4^q)%Z).
 { eapply Z.le_trans;[|exact A]. apply Z.pow_le_mono_r;lia. }
 assert (C:(4^Z.of_nat (level n)<=4^q)%Z) by (apply Z.pow_le_mono_r;lia).
 pose proof (Z.pow_gt_lin_r 4 q ltac:(lia) ltac:(lia)).
 change (4^Z.of_nat 4)%Z with 256%Z. lia.
Qed.
End lin3v22_cap.

Module lin3f85_top.
(* The returning level needs the actual margin and a bound on the gap.
   The suffix length and the calculation that paid for it stay here. *)
Import List lin3e17_val lin3e96_ind lin3e91_chain lin3e112_join lin3f10_guard lin3e714_reserve lin3e93_sweep lin3e112_cls.
Local Opaque p4.
Definition endStateM m (Pr:lin3e93_sweep.kd->nat->nat->Prop) (res:nat) (dst:Q*tape) :=
 exists (G gd:nat) (st:sst) r X kd hd y b,
  Z.of_nat gd=lin3e91_irr.gDeath (S (S m)) (lin3e72_ind.seqL (S m)) (lin3e96_ind.Fb0of m (lin3e112_join.aEBN m)) (lin3e17_val.dtsN (S (lin3e112_cls.qE m))) /\
  dst=lin3e96_ind.DthAt (S m) true gd
    (lin3e202_path.at_B m G (lin3f07_parent.endTail st)) /\
  lin3e25_body.Fin (lin3f07_parent.endTail st) /\ lin3e218_space.ample res G /\
  res+21<=y /\ (Z.of_nat G<=16*p4 (y+9))%Z /\
  lin3e714_reserve.margin r X kd hd y b st /\ Pr kd hd y.

(* A paid child fold gives the same line entry even for the first child. *)
Import lin3r_rules lin3e107_cfold lin3e706_join lin3f02_child lin3f28_entry lin3f40_gap lin3f40_pay.
Theorem paid_end m t g R c obj len st r X k h q b res (Pr:kd->nat->nat->Prop) :
 Nat.even m=false -> atChild m t g R c ->
 StepOKC (scE m) obj len st -> obj 0inf=incoming m t g R 0inf ->
 rOK r -> (0<=X)%Z -> lin3e714_reserve.margin r X k h q b st ->
 3*qE m+24<=q -> res+21<=q -> (Z.of_nat len<=7*p4 (q+9))%Z -> Pr k h q ->
 exists dst,c -[tm]->+ dst /\ endStateM m Pr res dst.
Proof.
 intros Odd At HS E0 Hr HX HM Lo1 Lo2 Len Hy.
 destruct (margin_pays m _ _ _ c len st r X k h q b res Odd At Hr HX HM Lo1 Lo2) as (HE & Hc & Hg).
 destruct (child_gap0 m _ _ _ c obj len st Odd At HS E0 HE Hc) as (dst & Run & gd & Eg & ->).
 eexists. split;[exact Run|].
 exists (Z.to_nat (lin3f07_class.ggR m len st-lin3e121_ind.costL m)),gd,st,r,X.
 exists k,h,q,b.
 split;[exact Eg|]. split;[unfold lin3e202_path.at_B;rewrite <-next_front;reflexivity|].
 split;[exact (lin3f07_parent.Fin_endTail st)|]. split;[unfold lin3e218_space.ample;(clear - Hg;lia)|].
 split;[exact Lo2|]. split;[|exact (conj HM Hy)].
 pose proof (lin3f77_gap.endGap_high r X k h q b st Hr HX HM) as Hgap.
 pose proof (lin3v22_cap.entry_fit m q Odd ltac:(lia)) as HK.
 rewrite Z2Nat.id by lia. rewrite lin3f77_gap.gap_split.
 rewrite lin3f81_top.p4_nine in Len |- *. clear -Len Hgap HK. lia.
Qed.
End lin3f85_top.

Module lin3zq_tail.
(* level 4: the count of blocks is 487, and one is left at the end *)
Import List lin3r_rules lin3e137_cnt lin3e705_end.
Lemma count4 : cntA 1 false=487.
Proof. exact (proj1 opening_counts). Qed.
Lemma left4 : leftCount 1=1.
Proof. unfold leftCount. rewrite count4. reflexivity. Qed.
End lin3zq_tail.
