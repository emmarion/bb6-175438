From L3 Require lin3e221_loop lin3e223_place lin3e224_class lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e547_product lin3e547_unit lin3e697_power lin3e772_index lin3e774_residue lin3e83_law lin3e92_inv lin3h17_e546_cut lin3h17_e546_gate lin3h68_root lin3h92_meter lin3i04_start lin3i20_start lin3w08_occ lin3w08_root lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3x03_mid lin3xd0_contact lin3xd0_root lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Local Notation level := lin3e221_loop.level.
Theorem contact_above k Q : (7<=k)%nat -> 64<=pK k -> limitL true k 2 ->
 (68317413375*2^70+2^62)*6*base_power k<2^38*(increase Q*(lin3i20_start.cL20*4096*Yq k 17 4)) -> 6*root_power k<contactL k Q.
Proof.
 intros K P64 L2 H. apply full_limitL in L2.
 assert (K6:(6<=k)%nat) by lia. assert (K3:(3<=k)%nat) by lia.
 pose proof (lin3w08_occ.contact_mass k Q K) as CM.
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
 destruct (lin3w08_occ.size_top k K) as (_ & MR).
 assert (P15:0<base_power k^15) by (apply Z.pow_pos_nonneg;[exact B|lia]).
 pose proof (lin3w08_occ.increase_n Q) as PI.
 set (cl:=lin3i20_start.cL20*4096) in *. set (MT:=lin3e224_class.magnify k*(17*(5*Bq k-1))) in *.
 assert (A5:increase Q*(cl*Yq k 17 4)*base_power k^15<=increase Q*startMassL true k).
 { rewrite F. replace (increase Q*(cl*Yq k 17 4)*base_power k^15) with (increase Q*Yq k 17 4*(cl*base_power k^15)) by ring.
   replace (increase Q*(MT*Yq k 17 4)) with (increase Q*Yq k 17 4*MT) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[exact PI|clear - Y;lia]|exact LL]. }
 pose proof (proj1 (Z.mul_lt_mono_pos_r (base_power k^15) _ _ P15) H) as A4.
 replace ((68317413375*2^70+2^62)*6*base_power k*base_power k^15) with ((68317413375*2^38+2^30)*6*(2^32*(base_power k*base_power k^15))) in A4 by (change (2^70) with (2^38*2^32);change (2^62) with (2^30*2^32);ring).
 rewrite <-RP in A4.
 replace (2^38*(increase Q*(cl*Yq k 17 4))*base_power k^15) with (2^38*(increase Q*(cl*Yq k 17 4)*base_power k^15)) in A4 by ring.
 rewrite <-CM in A5. unfold vL,lam2 in A5.
 change (2^38) with 274877906944 in A4. change (2^30) with 1073741824 in A4. change (2^54) with 18014398509481984 in S54.
 assert (R0:0<root_power k) by exact (proj1 (initial_ratio k K6)).
 revert A4 A5 MR EL S54 Kp R0. generalize (contactL k Q) (kap2K k) (root_power k) (M2K k) (limitMass k) (startMassL true k) (increase Q*(cl*Yq k 17 4)*base_power k^15) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)).
 clear. intros x kp R M lim S w p P0 A4 A5 MR EL S54 Kp R0.
 assert (Q1:lim<=17079353344*R) by lia. assert (Q2:32*kp<=R) by lia. lia.
Qed.
Definition muC : Z := muL lam2/26+1.
Lemma mu_c : 0<muC /\ muL lam2<=26*muC.
Proof. split;vm_compute;[reflexivity|discriminate]. Qed.
Theorem contact_below k a : (7<=k)%nat -> paired^Z.of_nat a*muC*startMassL true k<=limitMass k ->
 15*(12*Z.of_nat (upperP k)+16+4*contactL k (S (2*a)))<=396*root_power k.
Proof.
 intros K H. pose proof (lin3w08_occ.contact_mass k (S (2*a)) K) as E. rewrite (proj2 (paid_pair a)) in E.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite lin3w08_occ.limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:paired^Z.of_nat a*muL lam2*startMassL true k<=26*(paired^Z.of_nat a*muC*startMassL true k)).
 { apply (Z.le_trans _ (paired^Z.of_nat a*(26*muC)*startMassL true k)).
   - apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|exact (proj2 mu_c)].
   - apply Z.eq_le_incl. generalize (paired^Z.of_nat a) (startMassL true k) muC. clear. intros. ring. }
 pose proof (regPL k 1 ltac:(clear - K;lia)) as Rg. change (RegSz (upperP k)) in Rg.
 pose proof (lin3i04_start.tiny_pad (upperP k) ltac:(pose proof (proj1 Rg);lia)) as T6. change (2^20) with 1048576 in T6. change (4^Z.of_nat (upperP k)) with (root_power k) in T6.
 rewrite <-E in A. unfold vL in A. revert A H T T6. generalize (paired^Z.of_nat a*muC*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros. lia.
Qed.
Definition shortT (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& underRT k a muC &&&
 leZ (baseU k ((68317413375*2^70+2^62+1)*6)) (pairD a (2^38*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Theorem short_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> shortT k A=true ->
 (forall Q,(Q<S (2*a))%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (S (2*a)) /\
 6*root_power k<contactL k (S (2*a)) /\ 15*(12*Z.of_nat (upperP k)+16+4*contactL k (S (2*a)))<=396*root_power k.
Proof.
 intros K EA T. unfold shortT in T. repeat rewrite lazy_and in T. destruct T as (((Se & A1) & U) & O). apply Z.leb_le in A1.
 destruct (seed_ok k Se) as (P64 & Y17 & _). assert (A0:0<=A) by (clear - A1;lia). assert (K6:(6<=k)%nat) by (clear - K;lia).
 pose proof (under_mass k a A K EA Se muC (Z.lt_le_incl _ _ (proj1 mu_c)) U) as Um.
 pose proof (start_positive true k K6) as SP.
 assert (PP:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (Sa:limitL true k (2*a)).
 { apply full_limitL. change (increase (2*a)*startMassL true k<=limitMass k). rewrite (proj1 (paid_pair a)). refine (Z.le_trans _ _ _ _ Um).
   apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. pose proof (proj1 mu_c) as M0. revert PP M0. generalize (paired^Z.of_nat a) muC. clear. intros. nia. }
 assert (Lim:forall Q,(Q<S (2*a))%nat -> limitL true k Q) by (intros Q H;exact (@prior_limit true k Q (2*a) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa)).
 assert (Hi:6*root_power k<contactL k (S (2*a))).
 { apply contact_above;[exact K|exact P64|apply Lim;clear - A1 EA;lia|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k ((68317413375*2^70+2^62+1)*6) ltac:(vm_compute;discriminate))
     (pairD_ok A _ A0 (Z.mul_nonneg_nonneg (2^38) _ ltac:(vm_compute;discriminate) (Z.mul_nonneg_nonneg _ _ mul2_nn (cy_nn k Se)))) O) as H.
   rewrite (proj2 (paid_pair a)),EA. pose proof (base_pos k) as P.
   revert H P. generalize (base_power k) (paired^A) (muL lam2) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p u c H P.
   replace (2^38*(p*u*c)) with (p*(2^38*(u*c))) by (generalize (2^38);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia. }
 split;[exact Lim|]. split;[|split;[exact Hi|exact (contact_below k a K Um)]].
 intro L. apply full_limitL in L. change (increase (S (2*a))*startMassL true k<=limitMass k) in L.
 rewrite <-(lin3w08_occ.contact_mass k (S (2*a)) K) in L. rewrite lin3w08_occ.limit_form in L.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. assert (R:0<root_power k) by exact (proj1 (initial_ratio k K6)).
 unfold vL,lam2 in L. revert L Hi T K0 K1 R. generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). clear. intros. lia.
Qed.
Theorem shortRoot_ok n (m:nat) A : (7<=level n)%nat -> Z.of_nat (2*m+7)=A -> shortT (level n) A=true -> (S (lin3x03_mid.cutDate m 3)<lin3h92_meter.lastTurnL (level n))%nat ->
 lin3xd0_root.shortRootAt n m /\ 15*lin3e772_index.chargeAt (upperP (level n)) (lin3xd0_root.contactX n m)<=396*4^Z.of_nat (upperP (level n)).
Proof.
 intros K EA T Late. destruct (short_ok _ _ _ K EA T) as (Lim & Over & Hi & Lo).
 assert (EC:S (2*(2*m+7))=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;clear;lia). rewrite EC in *.
 change (contactL (level n) (lin3x03_mid.cutDate m 3)) with (lin3xd0_root.contactX n m) in Hi,Lo.
 change (root_power (level n)) with (4^Z.of_nat (upperP (level n))) in Hi,Lo.
 split;[|exact Lo]. split;[exact Lim|]. split;[exact Over|]. split;[|split;[|exact Late]].
 - unfold lin3xd0_contact.shortBand. split.
   + unfold lin3e772_index.chargeAt,lin3e774_residue.scale. clear - Hi. lia.
   + unfold lin3e772_index.chargeAt,lin3e774_residue.scale. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level n))) ltac:(discriminate)) as X. clear - Lo X. lia.
 - pose proof (proj1 (ap_facts (level n) K)) as F. clear - F Lo. lia.
Qed.
