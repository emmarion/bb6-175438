From L3 Require lin3e15_ucls lin3e221_loop lin3e223_place lin3e224_class lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e41_tow lin3e547_product lin3e573_order lin3e697_power lin3e772_bounds lin3e772_index lin3e83_law lin3e92_inv lin3h15_e504_hist lin3h15_e505_pay lin3h17_e546_cut lin3h17_e546_gate lin3h68_root lin3h92_meter lin3i04_start lin3i20_start lin3w08_occ lin3w08_root lin3w08_start lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3x03_mid lin3xb7_root lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e547_product lin3e573_order lin3e697_power lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Opaque startMass limitMass.
Local Notation level := lin3e221_loop.level.
Definition muA : Z := muL lam2/21+1.
Definition muB : Z := muL lam2/17.
Lemma mu_facts : 0<muA /\ 0<muB /\ muL lam2<=21*muA /\ 17*muB<=muL lam2 /\ muB<=muL lam2.
Proof. vm_compute. repeat split;discriminate. Qed.
Definition occ3T (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& leZ (pairU a (muA*(Yq k 17 4*lin3i04_start.N1))) (baseD k lin3i04_start.N2) &&&
 leZ (baseU k (68317413375*2^70+1)) (pairD a ((2^40-1)*(muB*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Lemma over_mass k inc : (7<=k)%nat -> 64<=pK k -> limitL true k 2 -> 0<=inc ->
 68317413375*2^70*base_power k<(2^40-1)*(inc*(lin3i20_start.cL20*4096*Yq k 17 4)) -> limitMass k<inc*startMassL true k.
Proof.
 intros K P64 L2 I0 H. apply full_limitL in L2.
 assert (K6:(6<=k)%nat) by lia. assert (K3:(3<=k)%nat) by lia.
 pose proof (lin3w08_occ.kap_start k K6) as [_ Kp]. pose proof (mass_scale true k K6) as M. unfold seedFactor in M. rewrite M in Kp.
 pose proof (start_positive true k K6) as SP. pose proof (lin3w08_root.line_start k K6) as F.
 assert (LL:lin3i20_start.cL20*4096*base_power k^15<=lin3e224_class.magnify k*(17*(5*Bq k-1))).
 { pose proof (lin3i20_start.sharp_start k K6 P64) as [A _]. rewrite (lin3i04_start.start_form k K6) in A.
   assert (B:0<base_power k) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
   assert (Y:0<Yq k 20 5) by (apply lin3e92_inv.Yq_pos;[exact K3|lia|unfold lin3e92_inv.expOK;lia]).
   revert A. generalize (lin3e224_class.magnify k*(17*(5*Bq k-1))). intros mt A.
   apply (Z.mul_le_mono_pos_r _ _ (Yq k 20 5*base_power k) ltac:(apply Z.mul_pos_pos;assumption)).
   replace (base_power k^16) with (base_power k^15*base_power k) in A by ring.
   replace (lin3i20_start.cL20*4096*base_power k^15*(Yq k 20 5*base_power k)) with
     (lin3i20_start.cL20*4096*Yq k 20 5*(base_power k^15*base_power k)) by ring.
   replace (mt*(Yq k 20 5*base_power k)) with (mt*Yq k 20 5*base_power k) by ring. exact A. }
 assert (Y:0<Yq k 17 4) by (apply lin3e92_inv.Yq_pos;[exact K3|lia|unfold lin3e92_inv.expOK;lia]).
 assert (B:0<base_power k) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
 assert (RP:root_power k=2^32*(base_power k*base_power k^15)).
 { rewrite (proj2 (lin3i20_start.sharp_start k K6 P64)). ring. }
 assert (I2:2^54<=increase 2) by (vm_compute;discriminate).
 assert (S54:2^54*startMassL true k<=limitMass k).
 { refine (Z.le_trans _ _ _ _ L2). apply Z.mul_le_mono_nonneg_r;[lia|exact I2]. }
 pose proof (lin3w08_occ.limit_form k) as EL.
 assert (MR:4*M2K k<=root_power k).
 { assert (E:M2K k=(root_power k-D02K k)/4) by reflexivity. rewrite E.
   pose proof (Z.mul_div_le (root_power k-D02K k) 4 ltac:(lia)). unfold D02K in *. lia. }
 refine (lin3w08_occ.over_alg (kap2K k) (startMassL true k) (limitMass k) (M2K k) (base_power k) (base_power k^15)
   (lin3e224_class.magnify k*(17*(5*Bq k-1))) (Yq k 17 4) inc (lin3i20_start.cL20*4096) (root_power k)
   Kp S54 EL MR RP _ (Z.lt_le_incl _ _ SP) F LL Y I0 H).
 apply Z.pow_pos_nonneg;[exact B|lia].
Qed.
Theorem occ3_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> occ3T k A=true ->
 let C:=S (2*a) in let x:=lin3e573_order.valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) C (lin3e259_index.markerAt 2 C) in
 (forall Q,(Q<C)%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k C /\
 17*root_power k-17*D02K k-68<4*x+root_power k/2^20 /\ 80*x<=421*root_power k.
Proof.
 intros K EA T C x. unfold occ3T in T. repeat rewrite lazy_and in T. destruct T as (((Se & A1) & U) & O). apply Z.leb_le in A1.
 destruct mu_facts as (Ma & Mb & Mu & Md & Mc).
 destruct (seed_ok k Se) as (P64 & Y17 & _). assert (A0:0<=A) by (clear - A1;lia). assert (K6:(6<=k)%nat) by (clear - K;lia).
 assert (PP:0<=paired^A) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y17)|exact n1_nn]).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok A _ A0 (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ Ma) YN)) (baseD_ok k _ n2_nn) U) as L.
 assert (CY:0<=lin3i20_start.cL20*4096*Yq k 17 4) by (apply Z.mul_nonneg_nonneg;[exact c20_nn|exact (Z.lt_le_incl _ _ Y17)]).
 assert (CZ:0<=(2^40-1)*(muB*(lin3i20_start.cL20*4096*Yq k 17 4))) by (apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Mb)|exact CY]]).
 pose proof (leZ_bounds _ _ _ _ (baseU_ok k (68317413375*2^70+1) ltac:(vm_compute;discriminate)) (pairD_ok A _ A0 CZ) O) as G.
 assert (Sa:limitL true k (2*a)).
 { apply lin3w08_root.line_sharp;[exact K|exact P64|exact Y17|]. rewrite (proj1 (paid_pair a)),EA.
   refine (Z.le_trans _ _ _ _ L). rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[exact PP|].
   revert YN Ma. generalize (Yq k 17 4*lin3i04_start.N1) muA. clear. intros. nia. }
 assert (Lim:forall Q,(Q<C)%nat -> limitL true k Q) by (unfold C;intros Q H;exact (@prior_limit true k Q (2*a) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa)).
 assert (Up:paired^A*muA*startMassL true k<=limitMass k).
 { rewrite (lin3w08_root.line_start k K6). apply lin3w08_start.sharp_seed;[exact K6|exact P64| |exact Y17|].
   - exact (Z.mul_nonneg_nonneg _ _ PP (Z.lt_le_incl _ _ Ma)).
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) L). rewrite <-!Z.mul_assoc. reflexivity. }
 assert (Dn:limitMass k<paired^A*muB*startMassL true k).
 { apply over_mass;[exact K|exact P64|apply Lim;unfold C;clear - A1 EA;lia|exact (Z.mul_nonneg_nonneg _ _ PP (Z.lt_le_incl _ _ Mb))|].
   pose proof (Z.pow_pos_nonneg 2 (scaleZ k) eq_refl (scale_nn k)) as P. rewrite <-base_form in P. revert G P.
   generalize (base_power k) (paired^A) muB (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p u c G P.
   replace ((2^40-1)*(p*u*c)) with (p*((2^40-1)*(u*c))) by (generalize (2^40-1);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ G). clear - P. lia. }
 pose proof (start_positive true k K6) as SP.
 pose proof (lin3w08_occ.contact_mass k C K) as E. change (lin3w08_occ.contactL k C) with x in E. unfold C in E. rewrite (proj2 (paid_pair a)),EA in E. fold C in E.
 assert (B1:paired^A*muL lam2*startMassL true k<=21*(paired^A*muA*startMassL true k)).
 { revert PP Mu SP. generalize (paired^A) (muL lam2) muA (startMassL true k). clear. intros p u v s P M S.
   replace (21*(p*v*s)) with (p*(21*v)*s) by ring. apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_l;assumption. }
 assert (B2:17*(paired^A*muB*startMassL true k)<=paired^A*muL lam2*startMassL true k).
 { revert PP Md SP. generalize (paired^A) (muL lam2) muB (startMassL true k). clear. intros p u v s P M S.
   replace (17*(p*v*s)) with (p*(17*v)*s) by ring. apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_l;assumption. }
 split;[exact Lim|]. split.
 - intro H. apply full_limitL in H. unfold C in H. rewrite (proj2 (paid_pair a)),EA in H.
   assert (S0:0<=paired^A*muB*startMassL true k) by (apply Z.mul_nonneg_nonneg;[exact (Z.mul_nonneg_nonneg _ _ PP (Z.lt_le_incl _ _ Mb))|exact (Z.lt_le_incl _ _ SP)]).
   revert S0 H Dn B2. generalize (paired^A*muB*startMassL true k) (paired^A*muL lam2*startMassL true k) (limitMass k). clear. intros. lia.
 - destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite <-E in B1,B2. rewrite lin3w08_occ.limit_form in Up,Dn.
   assert (M:root_power k-D02K k<4*M2K k+4).
   { assert (E0:M2K k=(root_power k-D02K k)/4) by reflexivity. rewrite E0. pose proof (Z.mod_pos_bound (root_power k-D02K k) 4 eq_refl). pose proof (Z.div_mod (root_power k-D02K k) 4 ltac:(discriminate)). clear - H H0. lia. }
   assert (Q:root_power k<1048576*(root_power k/1048576)+1048576) by (pose proof (Z.mod_pos_bound (root_power k) 1048576 eq_refl);pose proof (Z.div_mod (root_power k) 1048576 ltac:(discriminate));clear - H H0;lia).
   change (2^20) with 1048576. unfold vL,lam2 in B1,B2. pose proof (Nat2Z.is_nonneg (upperP k)) as P0.
   revert Up Dn B1 B2 K0 K1 T M Q P0. generalize (paired^A*muA*startMassL true k) (paired^A*muB*startMassL true k) x (kap2K k) (M2K k) (root_power k) (D02K k) (Z.of_nat (upperP k)) (root_power k/1048576).
   clear. intros. split;lia.
Qed.
Lemma Dt m : (2*(2*m+4+2)+3)%nat=lin3x03_mid.cutDate m 3. Proof. unfold lin3x03_mid.cutDate. lia. Qed.
Theorem thirdRoot_ok n (m:nat) A : (7<=level n)%nat -> Z.of_nat (2*m+7)=A -> occ3T (level n) A=true -> (S (lin3x03_mid.cutDate m 3)<lin3h92_meter.lastTurnL (level n))%nat ->
 lin3xb7_root.thirdRootAt n m /\
 (0<=@lin3h15_e505_pay.exitPay true (level n) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true (level n) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))<=11*4^Z.of_nat (upperP (level n)))%Z.
Proof.
 intros K EA T Late. pose proof (occ3_ok (level n) (2*m+7) A K EA T) as H. cbv zeta in H.
 assert (EC:S (2*(2*m+7))=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;clear;lia). rewrite EC in H.
 destruct H as (Lim & Over & Lo & Hi).
 pose proof (lin3xb7_root.third_price n m K) as Px. rewrite (Dt m) in Px.
 destruct (lin3xb7_root.third_mark m) as [Mk _]. rewrite (Dt m) in Mk. rewrite Mk,Px in Lo,Hi.
 unfold lin3xb7_root.thirdRootAt. cbv zeta. fold (upperP (level n)).
 set (x:=@lin3h15_e505_pay.exitPay true (level n) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))) in *.
 pose proof (regPL (level n) 1 ltac:(clear - K;lia)) as Rg. change (RegSz (upperP (level n))) in Rg.
 pose proof (lin3i04_start.tiny_pad (upperP (level n)) ltac:(pose proof (proj1 Rg);clear - H;lia)) as T6. change (2^20) with 1048576 in T6,Lo.
 assert (Dv:1048576*(root_power (level n)/1048576)<=root_power (level n)) by (apply Z.mul_div_le;reflexivity).
 change (root_power (level n)) with (4^Z.of_nat (upperP (level n))) in Lo,Hi,Dv.
 change (D02K (level n)) with (12*Z.of_nat (upperP (level n))+16) in Lo.
 assert (N0:0<=Z.of_nat (upperP (level n))) by (clear;lia).
 assert (Rng:lin3e772_bounds.mergeRange (upperP (level n)) (lin3e15_ucls.ue (lin3e41_tow.dcl (lowD (level n) 3))) x).
 { right. unfold lin3e772_index.chargeAt,lin3e772_index.edgeAt. pose proof (N2Z.is_nonneg (lin3e15_ucls.ue (lin3e41_tow.dcl (lowD (level n) 3)))) as U0.
   revert Lo Hi Dv T6 N0 U0. generalize (4^Z.of_nat (upperP (level n))) (Z.of_nat (upperP (level n))) (Z.of_N (lin3e15_ucls.ue (lin3e41_tow.dcl (lowD (level n) 3)))) x. clear. intros X p e y. generalize (X/1048576). intros. split;lia. }
 assert (F:lin3h68_root.firstOverL true (level n) (lin3x03_mid.cutDate m 3)) by exact (conj Lim Over).
 split;[|revert Lo Hi Dv T6 N0;generalize (4^Z.of_nat (upperP (level n))) (Z.of_nat (upperP (level n))) x;clear;intros X p y;generalize (X/1048576);intros;split;lia].
 split;[exact Lim|]. split;[exact Over|]. split.
 - apply lin3xb7_root.high_price;[exact K|exact F|rewrite <-EC;rewrite <-Nat.add_1_l,Nat.mul_comm,Nat.Div0.mod_add;reflexivity|]. rewrite Mk,Px. exact Rng.
 - split;[|exact Late]. revert Lo Hi Dv T6 N0. generalize (4^Z.of_nat (upperP (level n))). intro X. generalize (Z.of_nat (upperP (level n))) x. clear. intros p y Lo Hi Dv T6 N0.
   assert (X0:1048576<=X) by lia. assert (Y:1024*y+264<=5888*X) by lia.
   pose proof (Z.mul_le_mono_nonneg_l _ _ X ltac:(lia) Y) as W. replace (X*(1024*y+264)) with (1024*X*y+264*X) in W by ring. replace (X*(5888*X)) with (5888*(X*X)) in W by ring. lia.
Qed.
