From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e224_class lin3e227_upper lin3e257_measured lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvk lin3e38_lvl lin3e38_sz lin3e39_inst lin3e547_product lin3e547_unit lin3e555_order lin3e573_order lin3e697_power lin3e83_law lin3e92_inv lin3e9_unit lin3h05_origin lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h18_room lin3h68_root lin3h78_wide lin3h92_meter lin3h98_mass lin3i04_start lin3i20_start lin3i43_mass lin3v20_room lin3w08_occ lin3w08_pow lin3w08_root lin3w08_rootg lin3w08_start lin3x10_root lin3x11_turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e547_product lin3e547_unit lin3e555_order lin3e573_order lin3e697_power lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Local Notation APz := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation level := lin3e221_loop.level.
Definition m21 : nat := Z.to_nat 227878872970.
Lemma m21_val : Z.of_nat m21=227878872970.
Proof. unfold m21. apply Z2Nat.id. discriminate. Qed.
Local Opaque m21 lin3x11_turn.q21.
Lemma half21 : Z.of_nat (2*m21+6)=455757745946.
Proof. pose proof m21_val. lia. Qed.
Lemma limit_number21 : paired^455757745946*(14314643326784614859169330056839299072*lin3i04_start.N1)<=lin3i04_start.N2*2^33718356585127.
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.upN (paired,0)) 455757745946) (lin3w08_pow.upN (14314643326784614859169330056839299072*lin3i04_start.N1,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (lin3i04_start.N2,0)) (1,33718356585127))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w08_pow.powU_ok;[exact lin3w08_root.paired_pos|exact lin3w08_root.paired_up].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const|apply lin3w08_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Lemma k21 : (7<=21)%nat. Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma p64 : 64<=pK 21. Proof. rewrite lin3x11_turn.scale21. discriminate. Qed.
Theorem safe21 : limitL true 21 (4*m21+12).
Proof.
 rewrite <-(lin3w08_root.even_date m21). apply lin3w08_root.line_sharp;[exact k21|exact p64|exact lin3x11_turn.y21_pos|].
 rewrite (proj1 (paid_pair (2*m21+6))),half21,lin3x11_turn.y21_val. unfold base_power. rewrite lin3x11_turn.scale21.
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) limit_number21). rewrite <-!Z.mul_assoc. reflexivity.
Qed.
Theorem limit21 Q : (Q<=4*m21+12)%nat -> @lin3h17_e546_gate.rootLimit true 21 Q.
Proof. intro H. exact (@prior_limit true 21 Q (4*m21+12) ltac:(apply Nat.leb_le;reflexivity) H safe21). Qed.
Theorem high_contact k Q : (7<=k)%nat -> 64<=pK k -> limitL true k 2 ->
 (68317413375*2^70+2^62)*8*base_power k<2^38*(increase Q*(lin3i20_start.cL20*4096*Yq k 17 4)) -> 8*root_power k<contactL k Q.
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
 replace ((68317413375*2^70+2^62)*8*base_power k*base_power k^15) with ((68317413375*2^38+2^30)*8*(2^32*(base_power k*base_power k^15))) in A4 by (change (2^70) with (2^38*2^32);change (2^62) with (2^30*2^32);ring).
 rewrite <-RP in A4.
 replace (2^38*(increase Q*(cl*Yq k 17 4))*base_power k^15) with (2^38*(increase Q*(cl*Yq k 17 4)*base_power k^15)) in A4 by ring.
 rewrite <-CM in A5. unfold vL,lam2 in A5.
 change (2^38) with 274877906944 in A4. change (2^30) with 1073741824 in A4. change (2^54) with 18014398509481984 in S54.
 assert (R0:0<root_power k) by exact (proj1 (initial_ratio k K6)).
 revert A4 A5 MR EL S54 Kp R0. generalize (contactL k Q) (kap2K k) (root_power k) (M2K k) (limitMass k) (startMassL true k) (increase Q*(cl*Yq k 17 4)*base_power k^15) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)).
 clear. intros x kp R M lim S w p P0 A4 A5 MR EL S54 Kp R0.
 assert (Q1:lim<=17079353344*R) by lia. assert (Q2:32*kp<=R) by lia. lia.
Qed.
Lemma seed_nn : 0<=lin3h98_mass.seedHi 21.
Proof. vm_compute. discriminate. Qed.
Lemma lam2_T : lam2=lin3e39_inst.lamT 0. Proof. reflexivity. Qed.
Lemma zero_number : lam2^936841322246*lin3h98_mass.seedHi 21<=((lam2-1)*6*1048576)*16336*2^33718356585127.
Proof.
 assert (P:0<=(lam2-1)*6*1048576*16336) by (vm_compute;discriminate).
 rewrite lam2_T.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.lamU 0) 936841322246) (lin3w08_pow.upN (lin3h98_mass.seedHi 21,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN ((lam2-1)*6*1048576*16336,0)) (1,33718356585127))).
 - assert (L:0<=lin3e39_inst.lamT 0) by (vm_compute;discriminate).
   exact (lin3w08_pow.mulU_ok _ _ _ _ (Z.pow_nonneg _ _ L) seed_nn (lin3w08_pow.powU_ok _ _ _ L (lin3w08_pow.lamU_ok 0)) (lin3w08_pow.UB_const _ seed_nn)).
 - exact (lin3w08_pow.mulD_ok _ _ _ _ (lin3w08_pow.LB_const _ P) (lin3w08_pow.LB_two 33718356585127 ltac:(discriminate))).
 - vm_compute. reflexivity.
Qed.
Lemma base21 : base_power 21=2^33718356585127.
Proof. unfold base_power. rewrite lin3x11_turn.scale21. reflexivity. Qed.
Theorem zero21 (u:nat) : Z.of_nat u=936841322246 -> valueAt (lowD 21 3) (@lin3h15_e504_hist.due true 21 0%nat) u 0<=APz (upperP 21).
Proof.
 intro Ub.
 assert (K:(7<=21)%nat) by (repeat constructor). assert (K6:(6<=21)%nat) by (repeat constructor).
 apply (lin3h98_mass.vl_le (kap2K 21)). rewrite (lin3h98_mass.root_mass true 21 u 0 K (Nat.le_0_l _)).
 assert (G:gainAt lam2 u 0=lam2^936841322246).
 { unfold gainAt. rewrite Nat.sub_0_r,Ub. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l. }
 rewrite G. clear G. apply (lin3w08_rootg.close_line 21 _ K6).
 pose proof (mass_scale true 21 K6) as ES. unfold seedFactor in ES.
 assert (B9:2^9<=base_power 21) by (rewrite base21;apply Z.pow_le_mono_r;[reflexivity|discriminate]).
 pose proof (proj2 (lin3h98_mass.start_bracket 21 K6 B9)) as S1.
 pose proof zero_number as Bk. rewrite <-base21 in Bk.
 pose proof (lin3h98_mass.unit0_nonneg 21) as PU.
 assert (PG:0<=lam2^936841322246) by (apply Z.pow_nonneg;exact lin3i43_mass.lam_pos).
 revert ES S1 Bk PU PG.
 generalize (lin3h98_mass.unit0 21) (base_power 21) (startMass 21) (startMassL true 21) (lin3h98_mass.seedHi 21) (lam2^936841322246).
 intros U w s sL khi G1 ES S1 Bk PU PG.
 exact (lin3h98_mass.below_arith G1 sL s U w khi ((lam2-1)*6*1048576) PG PU ES S1 Bk).
Qed.
Theorem wide_contact k a c : (7<=k)%nat -> 0<=c -> muL lam2<=40*c -> paired^Z.of_nat a*c*startMassL true k<=limitMass k ->
 100*contactL k (S (2*a))<=1001*root_power k.
Proof.
 intros K C0 Mc H. pose proof (lin3w08_occ.contact_mass k (S (2*a)) K) as E. rewrite (proj2 (paid_pair a)) in E.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite lin3w08_occ.limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:paired^Z.of_nat a*muL lam2*startMassL true k<=40*(paired^Z.of_nat a*c*startMassL true k)).
 { apply (Z.le_trans _ (paired^Z.of_nat a*(40*c)*startMassL true k)).
   - apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|exact Mc].
   - apply Z.eq_le_incl. generalize (paired^Z.of_nat a) (startMassL true k). clear. intros. ring. }
 rewrite <-E in A. unfold vL in A. revert A H T. generalize (paired^Z.of_nat a*c*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros x kp M R K0 K1 R0 p P0 w A H T.
 assert (A1:68317413375*x+kp<=40*(68317413375*M+kp)) by lia. assert (A2:4*M<=R) by lia. lia.
Qed.
Lemma high_number21 : (68317413375*2^70+2^62+1)*8*2^33718356585127<=paired^455757745946*(2^38*(muL lam2*(lin3i20_start.cL20*4096*14314643326784614859169330056839299072))).
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.upN ((68317413375*2^70+2^62+1)*8,0)) (1,33718356585127))
   (lin3w08_pow.mulD (lin3w08_pow.powD (lin3w08_pow.dnN (paired,0)) 455757745946)
     (lin3w08_pow.dnN (2^38*(muL lam2*(lin3i20_start.cL20*4096*14314643326784614859169330056839299072)),0)))).
 - apply lin3w08_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;lia| |].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
   + apply lin3w08_pow.UB_two. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.powD_ok;exact lin3w08_root.paired_dn|apply lin3w08_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Theorem high21 : 8*root_power 21<contactL 21 (4*m21+13).
Proof.
 rewrite <-(lin3w08_occ.odd_date m21). apply high_contact;[exact k21|exact p64|exact (limit21 2 ltac:(clear;lia))|].
 rewrite (proj2 (paid_pair (2*m21+6))),half21,lin3x11_turn.y21_val. unfold base_power. rewrite lin3x11_turn.scale21.
 pose proof high_number21 as H.
 assert (P:0<2^33718356585127) by (apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]).
 revert H P. generalize (2^33718356585127),(paired^455757745946),(lin3i20_start.cL20*4096*14314643326784614859169330056839299072).
 generalize (muL lam2). clear. intros mu p w c H P. replace (2^38*(w*mu*c)) with (w*(2^38*(mu*c))) by ring.
 refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia.
Qed.
Lemma wide_number21 : paired^455757745946*(6831741338*(14314643326784614859169330056839299072*lin3i04_start.N1))<=lin3i04_start.N2*2^33718356585127.
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.upN (paired,0)) 455757745946) (lin3w08_pow.upN (6831741338*(14314643326784614859169330056839299072*lin3i04_start.N1),0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (lin3i04_start.N2,0)) (1,33718356585127))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w08_pow.powU_ok;[exact lin3w08_root.paired_pos|exact lin3w08_root.paired_up].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const|apply lin3w08_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Theorem wide21 : 100*contactL 21 (4*m21+13)<=1001*root_power 21.
Proof.
 rewrite <-(lin3w08_occ.odd_date m21). apply (wide_contact 21 (2*m21+6) 6831741338 k21);[discriminate|vm_compute;discriminate|].
 rewrite (lin3w08_root.line_start 21) by (apply Nat.leb_le;reflexivity).
 apply lin3w08_start.sharp_seed;[apply Nat.leb_le;reflexivity|exact p64| |exact lin3x11_turn.y21_pos|].
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|discriminate].
 - rewrite half21,lin3x11_turn.y21_val. unfold base_power. rewrite lin3x11_turn.scale21.
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) wide_number21). rewrite <-!Z.mul_assoc. reflexivity.
Qed.
Theorem lean21 : lin3x10_root.leanAtRoot 17 (4*m21+13).
Proof.
 pose proof high21 as A. pose proof wide21 as B.
 change (APz (upperP 21)<contactL 21 (4*m21+13)<tollL (upperP 21)).
 pose proof (regPL 21 1 ltac:(apply Nat.leb_le;reflexivity)) as Rg. change (RegSz (upperP 21)) in Rg.
 pose proof (lin3h78_wide.ap_form _ Rg) as Af. pose proof (lin3h78_wide.toll_form _ Rg) as Tf. pose proof (proj1 Rg) as T5.
 pose proof (lin3e38_lvk.p4_lin (upperP 21) ltac:(clear - T5;lia)) as Pl.
 change (root_power 21) with (4^Z.of_nat (upperP 21)) in A,B.
 revert A B Af Tf T5 Pl. generalize (contactL 21 (4*m21+13)) (upperP 21) (APz (upperP 21)) (tollL (upperP 21)).
 intros x P ap tl. generalize (4^Z.of_nat P). clear. intros. lia.
Qed.
Theorem over_high k Q : (7<=k)%nat -> 8*root_power k<contactL k Q -> ~limitL true k Q.
Proof.
 intros K A H. apply full_limitL in H.
 pose proof (lin3w08_occ.contact_mass k Q K) as E.
 rewrite <-E in H. rewrite lin3w08_occ.limit_form in H. destruct (lin3w08_occ.size_top k K) as (_ & MR).
 assert (R0:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 unfold vL,lam2 in H. revert H A MR R0. generalize (contactL k Q) (kap2K k) (M2K k) (root_power k) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)).
 clear. intros. lia.
Qed.
Theorem over21 : ~ @lin3h17_e546_gate.rootLimit true 21 (4*m21+13).
Proof. exact (over_high 21 (4*m21+13) k21 high21). Qed.
Lemma late21 : (4*m21+14<lin3h92_meter.lastTurnL 21)%nat.
Proof. rewrite lin3x11_turn.last21. pose proof m21_val. pose proof lin3x11_turn.q21_val. lia. Qed.
Theorem room21 : forall Q, (Q<4*m21+13)%nat -> lin3h05_origin.roomAtO true 17 Q.
Proof.
 intros Q H. pose proof (lin3v20_room.line_room 17 eq_refl ltac:(apply Nat.leb_le;reflexivity)) as (R1 & R2). change (level 17) with 21%nat in R1,R2.
 pose proof late21 as E.
 apply lin3h18_room.exact_roomO;[apply Nat.leb_le;reflexivity| |].
 - change (level 17) with 21%nat. rewrite lin3x11_turn.scale21. pose proof m21_val as V.
   revert V H. generalize m21. clear. intros. lia.
 - revert R1 E H. generalize m21 (lin3h92_meter.lastTurnL 21) (lin3e137_cnt.kL 18). clear. intros. lia.
Qed.
