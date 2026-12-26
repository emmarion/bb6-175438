From L3 Require lin3e127_toti lin3e223_place lin3e224_class lin3e227_upper lin3e257_measured lin3e259_index lin3e27_geo lin3e305_room lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e41_inv lin3e41_tow lin3e504_band lin3e547_bounds lin3e547_product lin3e547_unit lin3e550_scale lin3e555_order lin3e570_row lin3e573_order lin3e669_origin lin3e697_mass lin3e697_power lin3e772_index lin3e83_law lin3e92_inv lin3e9_unit lin3h15_e504_hist lin3h17_e546_gate lin3h68_root lin3i04_start lin3i20_start lin3w08_pow lin3w08_root lin3w08_start lin3w08_turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e305_room lin3e309_factors lin3e504_band lin3e547_product lin3e547_unit lin3e547_bounds lin3e550_scale lin3e555_order lin3e570_row lin3e573_order lin3e669_origin lin3e697_power lin3e697_mass lin3h15_e504_hist lin3h17_e546_gate lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Lemma limit_form k : limitMass k=68317413375*M2K k+kap2K k.
Proof. unfold limitMass,vL,lam2. lia. Qed.
Local Opaque startMass limitMass.
Local Notation dueL := (@lin3h15_e504_hist.due true).
Lemma kap_start k : (6<=k)%nat -> 0<=kap2K k<=startMass k.
Proof.
 intro K. split;[exact (kap_all k 0 ltac:(lia))|].
 rewrite initial_eq. unfold vL,lam2. pose proof (proj1 (lin3e504_band.due_band k 0 K ltac:(lia))). unfold lo2K in *. lia.
Qed.
Lemma over_alg (kp S lim M x P15 MT Y inc cl R:Z) :
 kp<=16336*S -> 2^54*S<=lim -> lim=68317413375*M+kp -> 4*M<=R -> R=2^32*(x*P15) -> 0<P15 -> 0<=S ->
 S=MT*Y -> cl*P15<=MT -> 0<Y -> 0<=inc ->
 68317413375*2^70*x<(2^40-1)*(inc*(cl*Y)) -> lim<inc*S.
Proof.
 intros Kp Ls El RM ER PP S0 ES LMT PY PI H.
 change (2^54) with 18014398509481984 in Ls. change (2^32) with 4294967296 in ER. change (2^70) with 1180591620717411303424 in H.
 change (2^40-1) with 1099511627775 in H.
 assert (A1:1099511627776*kp<=lim) by lia.
 assert (A2:1099511627775*lim<=1099511627776*(68317413375*M)) by lia.
 assert (A3:1099511627775*lim<=68317413375*1180591620717411303424*x*P15).
 { rewrite ER in RM. clear - A2 RM. lia. }
 assert (A4:68317413375*1180591620717411303424*x*P15<1099511627775*(inc*(cl*Y))*P15) by (apply Z.mul_lt_mono_pos_r;assumption).
 assert (A5:inc*(cl*Y)*P15<=inc*S).
 { rewrite ES. replace (inc*(cl*Y)*P15) with (inc*Y*(cl*P15)) by ring. replace (inc*(MT*Y)) with (inc*Y*MT) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|exact LMT]. }
 replace (1099511627775*(inc*(cl*Y))*P15) with (1099511627775*(inc*(cl*Y)*P15)) in A4 by ring. lia.
Qed.
Lemma increase_n Q : 0<=increase Q.
Proof. exact (proj1 (lin3h68_root.increase_step Q)). Qed.
Theorem sharp_over k Q : (7<=k)%nat -> 64<=pK k -> limitL true k 2 ->
 68317413375*2^70*base_power k<(2^40-1)*(increase Q*(lin3i20_start.cL20*4096*Yq k 17 4)) -> ~limitL true k Q.
Proof.
 intros K P64 L2 H L. apply full_limitL in L. apply full_limitL in L2. revert L. apply Z.lt_nge.
 assert (K6:(6<=k)%nat) by lia. assert (K3:(3<=k)%nat) by lia.
 pose proof (kap_start k K6) as [_ Kp]. pose proof (mass_scale true k K6) as M. unfold seedFactor in M. rewrite M in Kp.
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
 pose proof (limit_form k) as EL.
 assert (MR:4*M2K k<=root_power k).
 { assert (E:M2K k=(root_power k-D02K k)/4) by reflexivity. rewrite E.
   pose proof (Z.mul_div_le (root_power k-D02K k) 4 ltac:(lia)). unfold D02K in *. lia. }
 refine (over_alg (kap2K k) (startMassL true k) (limitMass k) (M2K k) (base_power k) (base_power k^15)
   (lin3e224_class.magnify k*(17*(5*Bq k-1))) (Yq k 17 4) (increase Q) (lin3i20_start.cL20*4096) (root_power k)
   Kp S54 EL MR RP _ (Z.lt_le_incl _ _ SP) F LL Y (increase_n Q) H).
 apply Z.pow_pos_nonneg;[exact B|lia].
Qed.
Definition contactL k C : Z := valueAt (lowD k 3) (dueL k 0%nat) C (markerAt 2 C).
Lemma marker_half C : (markerAt 2 C<=C)%nat.
Proof. unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. Qed.
Lemma spec_mass k h c a b t e n j x y z r C m :
 let d:=lin3e41_inv.d2T k h c a b t e n j x y z in
 LvD d -> (m<=C)%nat -> vL lam2 a (valueAt d r C m)=gainAt lam2 C m*vL lam2 a r.
Proof. intros d D J. exact (lin3e573_order.mass_mark d r C m D J). Qed.
Lemma marker_mass k C j : (7<=k)%nat -> (j<=C)%nat ->
 vL lam2 (kap2K k) (valueAt (lowD k 3) (dueL k 0%nat) C j)=gainAt lam2 C j*startMassL true k.
Proof.
 intros K J. destruct (bottom_ready k K) as [V _]. rewrite initial_eqL.
 exact (spec_mass k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (dueL k 0%nat) C j (proj1 V) J).
Qed.
Lemma contact_mass k C : (7<=k)%nat -> vL lam2 (kap2K k) (contactL k C)=increase C*startMassL true k.
Proof. intro K. exact (marker_mass k C _ K (marker_half C)). Qed.
Lemma size_top k : (7<=k)%nat -> 0<=kap2K k<=root_power k /\ 4*M2K k<=root_power k-12*Z.of_nat (upperP k)-16.
Proof.
 intro K. assert (K6:(6<=k)%nat) by lia. split.
 - split;[exact (kap_all k 0 ltac:(lia))|].
   destruct (initial_ratio k K6) as (P & _ & T & _). pose proof (proj2 (ceiling_bounds k K6)) as C.
   pose proof (proj1 (full_limit k 1) (safe_small k 1 K6 ltac:(lia))) as X.
   change (273269653501*startMass k<=limitMass k) in X. pose proof (kap_start k K6).
   cbv zeta in P. change (2^36) with 68719476736 in C. lia.
 - assert (E:M2K k=(root_power k-D02K k)/4) by reflexivity. rewrite E.
   pose proof (Z.mul_div_le (root_power k-D02K k) 4 ltac:(lia)) as H. unfold D02K,upperP in *. lia.
Qed.
Lemma four_alg (p mu l s:Z) : 0<=p -> 0<=s -> mu<=4*l -> p*mu*s<=4*(p*l*s).
Proof.
 intros P S H. replace (4*(p*l*s)) with (p*(4*l)*s) by ring.
 apply Z.mul_le_mono_nonneg_r;[exact S|]. apply Z.mul_le_mono_nonneg_l;[exact P|exact H].
Qed.
Lemma mu_four : muL lam2<=4*lam2.
Proof. vm_compute. discriminate. Qed.
Theorem low_contact k a : (7<=k)%nat ->
 paired^Z.of_nat a*lam2*startMassL true k<=limitMass k -> 4*contactL k (S (2*a))<=5*root_power k.
Proof.
 intros K H. pose proof (contact_mass k (S (2*a)) K) as E. rewrite (proj2 (paid_pair a)) in E.
 destruct (size_top k K) as [[K0 K1] T]. rewrite limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;vm_compute;discriminate).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:paired^Z.of_nat a*muL lam2*startMassL true k<=4*(paired^Z.of_nat a*lam2*startMassL true k)).
 { exact (four_alg _ _ _ _ P (Z.lt_le_incl _ _ SP) mu_four). }
 rewrite <-E in A. unfold vL in A. revert A H T. generalize (paired^Z.of_nat a*lam2*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros. lia.
Qed.
Lemma row_contact k C : (7<=k)%nat -> rowPrice (lowD k 3) (dueL k 0%nat) C<=contactL k C.
Proof.
 intro K. change (rowPrice (lowD k 3) (dueL k 0%nat) C) with (valueAt (lowD k 3) (dueL k 0%nat) C (C/2)).
 assert (H1:(C/2<=C)%nat) by (pose proof (Nat.Div0.mul_div_le C 2);lia).
 assert (H2:(C/2<=markerAt 2 C)%nat).
 { unfold markerAt. pose proof (Nat.Div0.div_le_mono C (C+1) 2 ltac:(lia)). lia. }
 pose proof (marker_mass k C (C/2) K H1) as A. pose proof (marker_mass k C _ K (marker_half C)) as B.
 fold (contactL k C) in B. pose proof (start_positive true k ltac:(clear - K;lia)) as SP.
 pose proof (lin3e555_order.gain_order lam2 C (C/2) C (markerAt 2 C) ltac:(vm_compute;discriminate) H1 (marker_half C) (le_n C) H2) as G.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ SP) G) as E. rewrite <-A,<-B in E. unfold vL,lam2 in E.
 revert E. generalize (valueAt (lowD k 3) (dueL k 0%nat) C (C/2)) (contactL k C) (kap2K k). clear. intros. lia.
Qed.
Theorem occupied_class k a : (7<=k)%nat ->
 paired^Z.of_nat a*lam2*startMassL true k<=limitMass k ->
 let C:=S (2*a) in let P:=upperP k in
 contactL k C<AP P /\ contactL k C<tollL P /\ 15*lin3e772_index.chargeAt P (contactL k C)<=112*4^Z.of_nat P /\ ~rootCaseL true k C.
Proof.
 intros K H C P. pose proof (low_contact k a K H) as L. fold C in L. change (root_power k) with (4^Z.of_nat P) in L.
 pose proof (regPL k 1 ltac:(lia)) as Rg. change (RegSz P) in Rg.
 pose proof (UK_R P Rg) as T1. fold (tollL P) in T1.
 pose proof (lin3e127_toti.AP_R P Rg) as T2. pose proof (L_A P Rg) as T3. pose proof (n_A P Rg) as T4. pose proof (proj1 Rg) as T5.
 pose proof (lin3i04_start.tiny_pad P ltac:(clear - T5;lia)) as T6. change (2^20) with 1048576 in T6.
 assert (A:contactL k C<AP P) by lia. assert (B:contactL k C<tollL P) by lia.
 split;[exact A|]. split;[exact B|]. split;[unfold lin3e772_index.chargeAt;lia|].
 pose proof (row_contact k C K) as J.
 intros [[X|[_ X]]|[X|[X _]]].
 - cbv zeta in X. change (dP (lowD k 3)) with P in X. lia.
 - cbv zeta in X. change (dP (lowD k 3)) with P in X. lia.
 - unfold rootFullL in X. cbv zeta in X. change (dP (lowD k 3)) with P in X. fold (contactL k C) in X. lia.
 - unfold C in X. replace (S (2*a)) with (1+a*2)%nat in X by lia. rewrite Nat.Div0.mod_add in X. discriminate.
Qed.
Local Notation m17 := lin3w08_root.m17.
Lemma over_number17 :
 (68317413375*2^70+1)*2^131712330407<=paired^1780303692*((2^40-1)*(muL lam2*(lin3i20_start.cL20*4096*55916575504654373208510050674409472))).
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.upN (68317413375*2^70+1,0)) (1,131712330407))
   (lin3w08_pow.mulD (lin3w08_pow.powD (lin3w08_pow.dnN (paired,0)) 1780303692)
     (lin3w08_pow.dnN ((2^40-1)*(muL lam2*(lin3i20_start.cL20*4096*55916575504654373208510050674409472)),0)))).
 - apply lin3w08_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;lia| |].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
   + apply lin3w08_pow.UB_two. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.powD_ok;exact lin3w08_root.paired_dn|apply lin3w08_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma odd_date m : (S (2*(2*m+6))=4*m+13)%nat.
Proof. lia. Qed.
Theorem over17 : ~ @lin3h17_e546_gate.rootLimit true 17 (4*m17+13).
Proof.
 rewrite <-(odd_date m17). apply sharp_over.
 - repeat constructor.
 - rewrite lin3w08_turn.scale17. discriminate.
 - exact (lin3w08_root.limit17 2 ltac:(clear;lia)).
 - rewrite (proj2 (paid_pair (2*m17+6))),lin3w08_root.half17,lin3w08_turn.y17_val. unfold base_power. rewrite lin3w08_turn.scale17.
   pose proof over_number17 as H.
   assert (P:0<2^131712330407) by (apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]).
   revert H P. generalize (2^131712330407),(paired^1780303692),(lin3i20_start.cL20*4096*55916575504654373208510050674409472).
   generalize (muL lam2). clear. intros. lia.
Qed.
Lemma low_number17 :
 paired^1780303692*lam2*55916575504654373208510050674409472*lin3i04_start.N1<=lin3i04_start.N2*2^131712330407.
Proof.
 rewrite <-!Z.mul_assoc.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.upN (paired,0)) 1780303692)
     (lin3w08_pow.upN (lam2*(55916575504654373208510050674409472*lin3i04_start.N1),0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (lin3i04_start.N2,0)) (1,131712330407))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w08_pow.powU_ok;[exact lin3w08_root.paired_pos|exact lin3w08_root.paired_up].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const|apply lin3w08_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Theorem class17 :
 let C:=(4*m17+13)%nat in let P:=upperP 17 in
 contactL 17 C<AP P /\ contactL 17 C<tollL P /\
 15*lin3e772_index.chargeAt P (contactL 17 C)<=112*4^Z.of_nat P /\ ~rootCaseL true 17 C.
Proof.
 cbv zeta. rewrite <-(odd_date m17). apply (occupied_class 17 (2*m17+6)).
 - repeat constructor.
 - rewrite (lin3w08_root.line_start 17) by (repeat constructor).
   apply lin3w08_start.sharp_seed.
   + repeat constructor.
   + rewrite lin3w08_turn.scale17. discriminate.
   + apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|vm_compute;discriminate].
   + exact lin3w08_turn.y17_pos.
   + rewrite lin3w08_root.half17,lin3w08_turn.y17_val. unfold base_power. rewrite lin3w08_turn.scale17. exact low_number17.
Qed.
