From L3 Require Import c5_to_xv5_slot e20_to_xh4_ser e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e495_to_e498_short e726_to_xu2_inst
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read.
(* The numbers of level 6: rootDate 6 = 844 and the root is empty; lastTurn 6 = 867 and the stop is MergeTwo, full. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3e27_geo lin3e35_kap.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e671_law lin3e697_power lin3e259_index.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate.
From L3 Require lin3i04_start lin3i20_start.
Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start.
Local Opaque rootDate lastTurn.
Import lin3w48_pow lin3w11_tests lin3w48_fast.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque rootDate lastTurn pK Yq.
Local Notation measured := lin3e699_pin.measured.
From L3 Require lin3e27_geo.
Import lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order
 lin3e699_guard lin3e699_bound lin3e671_law.
From L3 Require lin3i04_start lin3i20_start.
Import lin3i04_start lin3i20_start lin3e547_product lin3e309_factors lin3e38_fin.
Local Open Scope Z_scope.
Local Opaque rootDate lastTurn pK Yq.
Import lin3y03_num.
Section Turn6.
Variables (k:nat) (Q:Z).
Hypothesis K : (4<=k)%nat.
Hypothesis Q1 : 1<=Q.
Local Notation y := (measured k (Z.to_nat Q)).
Lemma le_ok6 c a : 0<=c -> 0<=a -> leT k Q c a=true -> c*y<=a*2^pK k.
Proof.
 intros C A H. rewrite (meter_form k Q Q1). refine (leZ_bounds _ _ _ _ _ (powD2_ok k a A) H).
 apply mulU_ok;[apply Z.pow_nonneg;exact lam2_nn|exact (cy_nn k K c C)|apply zpU_ok;[exact lam2_nn|lia|apply UB_const;exact lam2_nn]|apply UB_const;exact (cy_nn k K c C)].
Qed.
End Turn6.
Lemma limit_high k : (4<=k)%nat -> 4*limitMass k<=lam2*root_power k.
Proof.
 intro K. pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A |- *.
 pose proof (lin3w13_rootg.kap_nn k K) as B.
 assert (M:4*M2K k<=root_power k).
 { rewrite lin3w13_rootg.m2_form,lin3w13_rootg.rp_form.
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)). lia. }
 unfold lam2. lia.
Qed.
Lemma over_arith (I m y x lim l:Z) : 0<x -> 0<=I -> I*m<=lim -> y*x^16<=m*x -> 4*lim<=l*(2^32*x^16) -> l*2^30*x<I*y -> False.
Proof.
 intros B I0 L S U H.
 assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
 assert (E16:x^16=x^15*x) by (change 16 with (Z.succ 15);rewrite Z.pow_succ_r by discriminate;apply Z.mul_comm).
 rewrite E16 in S,U. revert P15 S U. generalize (x^15). intros w W S U.
 change (2^30) with 1073741824 in H. change (2^32) with 4294967296 in U.
 pose proof (proj1 (Z.mul_lt_mono_pos_r (w*x) _ _ (Z.mul_pos_pos _ _ W B)) H) as H1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ I0 S) as S1.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x ltac:(lia) L) as L1.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x ltac:(lia) U) as U1.
 replace (I*(y*(w*x))) with (I*y*(w*x)) in S1 by ring. replace (I*m*x) with (I*(m*x)) in L1 by ring.
 replace (l*(4294967296*(w*x))*x) with (4*(l*1073741824*x*(w*x))) in U1 by ring. replace (4*lim*x) with (4*(lim*x)) in U1 by ring. lia.
Qed.
Theorem over_limit k C : (4<=k)%nat -> 64<=pK k -> 0<=increase C ->
 lam2*2^30*base_power k<increase C*(cL20*4096*Yq k 20 5) -> ~rootLimit k C.
Proof.
 intros K P I0 H L. apply (proj1 (full_limit k C)) in L.
 destruct (sharp_start k K P) as [S E]. pose proof (limit_high k K) as U. rewrite E in U.
 assert (B:0<base_power k) by (rewrite lin3w13_rootg.bp_form;apply Z.pow_pos_nonneg;lia).
 exact (over_arith _ _ _ _ _ _ B I0 L S U H).
Qed.
Lemma pair_nn : 0<=paired. Proof. vm_compute. discriminate. Qed.
Lemma pn_nn a : 0<=paired^a. Proof. exact (Z.pow_nonneg _ _ pair_nn). Qed.
Lemma pairU_ok e c : 0<=e -> 0<=c -> UB (paired^e*c) (pairU e c).
Proof. intros E C. exact (mulU_ok _ _ _ _ (pn_nn _) C (zpU_ok _ _ _ pair_nn E (UB_const _ pair_nn)) (UB_const _ C)). Qed.
Lemma pairD_ok e c : 0<=e -> 0<=c -> LB (paired^e*c) (pairD e c).
Proof. intros E C. exact (mulD_ok _ _ _ _ (zpD_ok _ _ _ E (LB_const _ pair_nn)) (LB_const _ C)). Qed.
Lemma limit_at k (C:nat) (I J:Z) : (4<=k)%nat -> 64<=pK k -> lin3e547_product.increase C=I -> 0<=I -> I*massY k<=J -> J<=N2*2^pK k -> rootLimit k C.
Proof.
 intros K P E I0 A B. apply full_limit. rewrite E. apply sharp_limit;[clear - K;lia|exact P|exact I0|]. unfold base_power. rewrite <-Z.mul_assoc. exact (Z.le_trans _ _ _ A B).
Qed.
Lemma over_at k (C:nat) (I:Z) : (4<=k)%nat -> 64<=pK k -> lin3e547_product.increase C=I -> 0<=I -> (lam2*2^30+1)*2^pK k<=I*lowY k -> ~rootLimit k C.
Proof.
 intros K P E I0 A. apply (over_limit k C K P);rewrite E;[exact I0|]. unfold base_power.
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(clear - P;lia)) as W. refine (Z.lt_le_trans _ _ _ _ A). rewrite Z.mul_add_distr_r. clear - W. lia.
Qed.
Lemma top_nn C : 0<=topL C. Proof. unfold topL. destruct (Z.even C);vm_compute;discriminate. Qed.
Section Date.
Variable C:Z.
Hypothesis C4 : 4<=C.
Local Notation cn := (Z.to_nat C).
Lemma half_nn : 2<=C/2. Proof. apply Z.div_le_lower_bound;lia. Qed.
Lemma split_c : C=2*(C/2)+(if Z.even C then 0 else 1).
Proof. pose proof (Z.div_mod C 2 ltac:(discriminate)) as D. rewrite (Zmod_even C) in D. exact D. Qed.
Lemma top_gain : lin3e547_product.increase cn=paired^(C/2)*topL C.
Proof.
 pose proof split_c as D. pose proof (paid_pair (Z.to_nat (C/2))) as (I1 & I2). rewrite Z2Nat.id in I1,I2 by lia.
 unfold topL. destruct (Z.even C).
 - replace cn with (2*Z.to_nat (C/2))%nat by lia. rewrite I1. ring.
 - replace cn with (S (2*Z.to_nat (C/2)))%nat by lia. exact I2.
Qed.
Lemma paired_big : 31999<=paired^(C/2).
Proof.
 refine (Z.le_trans _ (paired^1) _ _ _);[rewrite Z.pow_1_r;vm_compute;discriminate|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|]. pose proof half_nn. lia.
Qed.
End Date.
Section Root.
Variables (k:nat) (C:Z).
Hypothesis K : (4<=k)%nat.
Hypothesis P : 64<=pK k.
Hypothesis C4 : 4<=C.
Local Notation cn := (Z.to_nat C).
Lemma low_nn : 0<=lowY k. Proof. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|exact (Z.lt_le_incl _ _ (y_pos k K))]. Qed.
Lemma under_ok L f : 0<=L -> 0<=f<=31999 -> underP k C L f=true -> (1000*(paired^(C/2)*L)+f)*Yq k 20 5*N1<=f*(N2*base_power k).
Proof.
 intros L0 F H. pose proof (mass_nn k K) as M. pose proof (paired_big C C4) as B. assert (N0:0<=N2) by (vm_compute;discriminate).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok (C/2) ((1000*L+1)*massY k) ltac:(lia) ltac:(apply Z.mul_nonneg_nonneg;lia)) (powD2_ok k (f*N2) ltac:(apply Z.mul_nonneg_nonneg;lia)) H) as G.
 unfold base_power. set (p:=paired^(C/2)) in *. clearbody p.
 replace (f*(N2*2^pK k)) with (f*N2*2^pK k) by ring. refine (Z.le_trans _ _ _ _ G).
 replace ((1000*(p*L)+f)*Yq k 20 5*N1) with ((1000*(p*L)+f)*massY k) by (unfold massY;ring).
 replace (p*((1000*L+1)*massY k)) with ((1000*(p*L)+p)*massY k) by ring. apply Z.mul_le_mono_nonneg_r;[exact M|clear - B F;lia].
Qed.
Lemma above_ok L c m : 0<=L -> 0<=c -> 0<=m -> aboveP k C L c m=true -> c*base_power k<=m*(paired^(C/2)*L*lowY k).
Proof.
 intros L0 C0 M0 H. pose proof low_nn as Y.
 pose proof (leZ_bounds _ _ _ _ (powU2_ok k c C0) (pairD_ok (C/2) (m*L*lowY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ (Z.mul_nonneg_nonneg _ _ M0 L0) Y)) H) as G.
 unfold base_power. refine (Z.le_trans _ _ _ G _). apply Z.eq_le_incl. ring.
Qed.
Lemma date_ok : limitP k C=true -> aboveP k C (topL C) (lam2*2^30+1) 1=true -> rootDate k=cn.
Proof.
 intros H1 H2. pose proof (split_c C) as D. pose proof (mass_nn k K) as M.
 assert (N3:0<=lam2*2^30+1) by (vm_compute;discriminate). apply (above_ok (topL C) (lam2*2^30+1) 1 (top_nn C) N3 ltac:(discriminate)) in H2. rewrite Z.mul_1_l in H2.
 pose proof (over_at k cn _ K P (top_gain C C4) (Z.mul_nonneg_nonneg _ _ (pn_nn _) (top_nn C)) H2) as Ov.
 assert (Mu:0<=muL lam2) by (vm_compute;discriminate). assert (Nn:0<=N2) by (vm_compute;discriminate).
 assert (Li:rootLimit k (cn-1)%nat).
 { unfold limitP in H1. destruct (Z.even C).
   - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2-1) (muL lam2*massY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ Mu M)) (powD2_ok k N2 Nn)) in H1.
     pose proof (proj2 (paid_pair (Z.to_nat (C/2-1)))) as I. rewrite Z2Nat.id in I by lia. replace (S (2*Z.to_nat (C/2-1)))%nat with (cn-1)%nat in I by lia.
     refine (limit_at k _ _ _ K P I (Z.mul_nonneg_nonneg _ _ (pn_nn _) Mu) _ H1). rewrite <-Z.mul_assoc. apply Z.le_refl.
   - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2) (1*massY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ Z.le_0_1 M)) (powD2_ok k N2 Nn)) in H1.
     pose proof (proj1 (paid_pair (Z.to_nat (C/2)))) as I. rewrite Z2Nat.id in I by lia. replace (2*Z.to_nat (C/2))%nat with (cn-1)%nat in I by lia.
     refine (limit_at k _ _ _ K P I (pn_nn _) _ H1). rewrite Z.mul_1_l. apply Z.le_refl. }
 assert (E:cn=S (cn-1)) by lia. rewrite E. apply (lin3w13_rootg.date_between k _ K Li). rewrite <-E. exact Ov.
Qed.
End Root.
Theorem root_gen k C : (4<=k)%nat -> 64<=pK k -> 4<=C -> Z.even C=true -> limitP k C=true -> aboveP k C (topL C) (lam2*2^30+1) 1=true -> underP k C 1 31999=true ->
 rootDate k=Z.to_nat C /\ lin3e670_initial.rootEmpty k (Z.to_nat C).
Proof.
 intros K P C4 Ev T1 T2 T3. split;[exact (date_ok k C K P C4 T1 T2)|].
 pose proof (split_c C) as D. rewrite Ev in D.
 assert (E:Z.to_nat C=(2*Z.to_nat (C/2))%nat) by lia.
 split;[rewrite E,Nat.mul_comm;apply Nat.Div0.mod_mul|].
 apply (lin3w27_under.under_ap_sharp k (Z.to_nat C) (markerAt 2 (Z.to_nat C)) K P).
 - unfold markerAt. pose proof (Nat.Div0.mul_div_le (Z.to_nat C+1) 2). lia.
 - pose proof (under_ok k C K C4 1 31999 ltac:(discriminate) ltac:(split;discriminate) T3) as H. rewrite Z.mul_1_r in H.
   pose proof (proj1 (paid_pair (Z.to_nat (C/2)))) as I. rewrite <-E in I. rewrite Z2Nat.id in I by lia.
   change (gainAt lam2 (Z.to_nat C) (markerAt 2 (Z.to_nat C))) with (lin3e547_product.increase (Z.to_nat C)). rewrite I. exact H.
Qed.
Lemma measured_mono k a b : (4<=k)%nat -> (a<=b)%nat -> measured k a<=measured k b.
Proof.
 intros K A. unfold lin3e699_pin.measured. apply Z.mul_le_mono_nonneg_l;[exact (Z.lt_le_incl _ _ (y_pos k K))|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|lia].
Qed.
Theorem turn_gen k Q : (6<=k)%nat -> 2<=Q -> leT k (Q-1) (160*1021*256*1021*2) 1=true -> geT k Q (160*1021) 1=true -> leT k Q (75*1021*1048576+1) (11*1048576)=true ->
 lastTurn k=Z.to_nat Q /\ stopP k Full.
Proof.
 intros K Q2 T1 T2 T3.
 apply (le_ok6 k (Q-1) (lin3r_rules.le_4_6 _ K) ltac:(lia)) in T1;[|discriminate|discriminate]. apply (ge_ok k Q (lin3r_rules.le_4_6 _ K) ltac:(lia)) in T2;[|discriminate|discriminate].
 apply (le_ok6 k Q (lin3r_rules.le_4_6 _ K) ltac:(lia)) in T3;[|discriminate|discriminate].
 pose proof (lin3w02_s16gen.measured_pos k (Z.to_nat (Q-1))) as P0.
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & Low).
 assert (E:lastTurn k=Z.to_nat Q).
 { destruct (Nat.lt_trichotomy (lastTurn k) (Z.to_nat Q)) as [L|[L|L]];[|exact L|].
   - exfalso. unfold turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top. pose proof (measured_mono k (lastTurn k) (Z.to_nat (Q-1)) (lin3r_rules.le_4_6 _ K) ltac:(lia)) as M. lia.
   - exfalso. pose proof (Low _ L) as H. unfold turnsOK in H. apply Z.ltb_lt in H. rewrite lin3w02_s16gen.charge_measured in H. lia. }
 split;[exact E|]. unfold stopP. cbv zeta. rewrite E. unfold lin3v04_band.fullBand. cbv zeta.
 split;[split;lia|lia].
Qed.
Local Opaque limitP aboveP underP leT geT.
Lemma scale6 : 64<=pK 6. Proof. rewrite scale_ok. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Theorem root6 : rootDate 6=844%nat /\ lin3e670_initial.rootEmpty 6 844.
Proof.
 refine (root_gen 6 844 (ltac:(lia)) scale6 _ (eq_refl true) _ _ _);[discriminate| | |];vm_cast_no_check (eq_refl true).
Qed.
Theorem turn6 : lastTurn 6=867%nat /\ stopP 6 Full.
Proof.
 refine (turn_gen 6 867 (le_n _) _ _ _ _);[discriminate| | |];vm_cast_no_check (eq_refl true).
Qed.
