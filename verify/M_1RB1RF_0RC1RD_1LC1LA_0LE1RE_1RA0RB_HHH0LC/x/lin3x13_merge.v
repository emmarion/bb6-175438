From L3 Require lin3e223_place lin3e224_class lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e547_product lin3e547_unit lin3e697_power lin3e83_law lin3e92_inv lin3h68_root lin3i04_start lin3i20_start lin3w08_occ lin3w08_pow lin3w08_root lin3w08_start lin3x10_good lin3x11_root lin3x11_turn lin3x13_win.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Local Notation m21 := lin3x11_root.m21.
Local Notation contactL := lin3w08_occ.contactL.
Local Opaque lin3x11_root.m21 lin3x11_turn.q21.
Theorem contact_above k Q : (7<=k)%nat -> 64<=pK k -> limitL true k 2 ->
 (68317413375*2^70+2^62)*33*base_power k<2^40*(increase Q*(lin3i20_start.cL20*4096*Yq k 17 4)) -> 33*root_power k<4*contactL k Q.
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
 replace ((68317413375*2^70+2^62)*33*base_power k*base_power k^15) with ((68317413375*2^38+2^30)*33*(2^32*(base_power k*base_power k^15))) in A4 by (change (2^70) with (2^38*2^32);change (2^62) with (2^30*2^32);ring).
 rewrite <-RP in A4.
 replace (2^40*(increase Q*(cl*Yq k 17 4))*base_power k^15) with (2^40*(increase Q*(cl*Yq k 17 4)*base_power k^15)) in A4 by ring.
 rewrite <-CM in A5. unfold vL,lam2 in A5.
 change (2^40) with 1099511627776 in A4. change (2^38) with 274877906944 in A4. change (2^30) with 1073741824 in A4. change (2^54) with 18014398509481984 in S54.
 assert (R0:0<root_power k) by exact (proj1 (initial_ratio k K6)).
 revert A4 A5 MR EL S54 Kp R0. generalize (contactL k Q) (kap2K k) (root_power k) (M2K k) (limitMass k) (startMassL true k) (increase Q*(cl*Yq k 17 4)*base_power k^15) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)).
 clear. intros x kp R M lim S w p P0 A4 A5 MR EL S54 Kp R0.
 assert (Q1:lim<=17079353344*R) by lia. assert (Q2:32*kp<=R) by lia. lia.
Qed.
Theorem contact_below k a c : (7<=k)%nat -> 0<=c -> 100*muL lam2<=3336*c -> paired^Z.of_nat a*c*startMassL true k<=limitMass k ->
 100*contactL k (S (2*a))<=835*root_power k.
Proof.
 intros K C0 Mc H. pose proof (lin3w08_occ.contact_mass k (S (2*a)) K) as E. rewrite (proj2 (paid_pair a)) in E.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite lin3w08_occ.limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:100*(paired^Z.of_nat a*muL lam2*startMassL true k)<=3336*(paired^Z.of_nat a*c*startMassL true k)).
 { revert P Mc. generalize (paired^Z.of_nat a),(muL lam2). revert SP. generalize (startMassL true k). clear. intros s0 SP p mu P Mc.
   replace (100*(p*mu*s0)) with (p*(100*mu)*s0) by ring. replace (3336*(p*c*s0)) with (p*(3336*c)*s0) by ring.
   apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|exact Mc]. }
 rewrite <-E in A. unfold vL in A. revert A H T. generalize (paired^Z.of_nat a*c*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros x kp M R K0 K1 R0 p P0 w A H T.
 assert (A1:100*(68317413375*x+kp)<=3336*(68317413375*M+kp)) by lia. assert (A2:4*M<=R) by lia. lia.
Qed.
Lemma above_number : (68317413375*2^70+2^62+1)*33*2^33718356585127<=paired^455757745946*(2^40*(muL lam2*(lin3i20_start.cL20*4096*14314643326784614859169330056839299072))).
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.upN ((68317413375*2^70+2^62+1)*33,0)) (1,33718356585127))
   (lin3w08_pow.mulD (lin3w08_pow.powD (lin3w08_pow.dnN (paired,0)) 455757745946)
     (lin3w08_pow.dnN (2^40*(muL lam2*(lin3i20_start.cL20*4096*14314643326784614859169330056839299072)),0)))).
 - apply lin3w08_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;lia| |].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
   + apply lin3w08_pow.UB_two. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.powD_ok;exact lin3w08_root.paired_dn|apply lin3w08_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma below_number : paired^455757745946*(8200000000*(14314643326784614859169330056839299072*lin3i04_start.N1))<=lin3i04_start.N2*2^33718356585127.
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.upN (paired,0)) 455757745946) (lin3w08_pow.upN (8200000000*(14314643326784614859169330056839299072*lin3i04_start.N1),0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (lin3i04_start.N2,0)) (1,33718356585127))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w08_pow.powU_ok;[exact lin3w08_root.paired_pos|exact lin3w08_root.paired_up].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const|apply lin3w08_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Theorem above21 : 33*root_power 21<4*contactL 21 (4*m21+13).
Proof.
 rewrite <-(lin3w08_occ.odd_date m21). apply contact_above;[exact lin3x11_root.k21|exact lin3x11_root.p64|exact (lin3x11_root.limit21 2 ltac:(clear;lia))|].
 rewrite (proj2 (paid_pair (2*m21+6))),lin3x11_root.half21,lin3x11_turn.y21_val. unfold base_power. rewrite lin3x11_turn.scale21.
 pose proof above_number as H.
 assert (P:0<2^33718356585127) by (apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]).
 revert H P. generalize (2^33718356585127),(paired^455757745946),(lin3i20_start.cL20*4096*14314643326784614859169330056839299072).
 generalize (muL lam2). clear. intros mu p w c H P. replace (2^40*(w*mu*c)) with (w*(2^40*(mu*c))) by ring.
 refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia.
Qed.
Theorem below21 : 100*contactL 21 (4*m21+13)<=835*root_power 21.
Proof.
 rewrite <-(lin3w08_occ.odd_date m21). apply (contact_below 21 (2*m21+6) 8200000000 lin3x11_root.k21);[discriminate|vm_compute;discriminate|].
 rewrite (lin3w08_root.line_start 21) by (apply Nat.leb_le;reflexivity).
 apply lin3w08_start.sharp_seed;[apply Nat.leb_le;reflexivity|exact lin3x11_root.p64| |exact lin3x11_turn.y21_pos|].
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|discriminate].
 - rewrite lin3x11_root.half21,lin3x11_turn.y21_val. unfold base_power. rewrite lin3x11_turn.scale21.
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) below_number). rewrite <-!Z.mul_assoc. reflexivity.
Qed.
Lemma first21 : lin3h68_root.firstOverL true 21 (4*m21+13).
Proof.
 split;[|exact lin3x11_root.over21]. intros q H. apply lin3x11_root.limit21. clear - H. lia.
Qed.
Theorem merge_win21 : lin3x10_good.mergeWin 17 (4*m21+13).
Proof.
 apply (lin3x13_win.merge_win_gen 17 (4*m21+13) lin3x11_root.k21 first21).
 - exact (Z.lt_le_incl _ _ above21).
 - exact below21.
Qed.
