(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e26_to_e485_digits e309_factors_to_numbers
 e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e445_to_i49_final e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e697_to_e698_second e774_to_xf2_cut e83_to_e89_tokj e92_to_e509_factor i04_to_w08_occ i24_to_x05_three v18_to_w43_level
 w22_to_xh1_guard w27_to_xt0_tall w41_to_xt7_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3exd_stop.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation measured := lin3e699_pin.measured.
Lemma LpN_three n : 3*Z.of_N (lin3b1_jump.LpN n)+1=4^(Z.of_nat n+1).
Proof.
 induction n as [|n IH];[reflexivity|]. cbn [lin3b1_jump.LpN]. rewrite N2Z.inj_add,N2Z.inj_mul. change (Z.of_N 4) with 4. change (Z.of_N 1) with 1.
 replace (Z.of_nat (S n)+1) with (Z.of_nat n+1+1) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem pK_closed k : (1<=k)%nat -> 3*pK k=23*4^Z.of_nat k-11.
Proof.
 intro K. rewrite lin3e92_crossz.pK_l. unfold lin3e35_kap.lK. pose proof (LpN_three (k-1)) as H. replace (Z.of_nat (k-1)+1) with (Z.of_nat k) in H by lia. lia.
Qed.
Theorem pK_succ k : (1<=k)%nat -> pK (S k)=4*pK k+11.
Proof.
 intro K. pose proof (pK_closed k K) as A. pose proof (pK_closed (S k) ltac:(lia)) as B. rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia. lia.
Qed.
Theorem Yq_closed k : Yq k 20 5=2^50*(1479*1021^3*(87+30*4^Z.of_nat k)).
Proof.
 unfold Yq,lin3e83_law.cqK,lin3e83_law.uK. rewrite lin3e83_law.p2_pow. change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50. ring.
Qed.
Lemma meas_pos k q : (6<=k)%nat -> 0<measured k q.
Proof. intro K. unfold measured. pose proof (lin3w13_rootg.yq_pos k K). apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;[reflexivity|lia]]. Qed.
End lin3exd_stop.

Module lin3exf_root.
Notation Yq := lin3e83_law.Yq.
Notation lam2 := lin3e27_geo.lam2.
Notation mu := (lin3e27_geo.muL lin3e27_geo.lam2).
Notation paired := lin3e697_power.paired.
Definition XR (k:nat) (a:Z) : Z := paired^a*Yq k 20 5.
Lemma paired_val : paired=lam2*mu. Proof. reflexivity. Qed.
Lemma xr_pos k a : (6<=k)%nat -> 0<=a -> 0<XR k a.
Proof. intros K A. unfold XR. pose proof (lin3w13_rootg.yq_pos k K). apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;[reflexivity|exact A]|lia]. Qed.
Lemma xr_succ k a : 0<=a -> XR k (a+1)=paired*XR k a.
Proof. intro A. unfold XR. rewrite Z.pow_add_r by lia. ring. Qed.
Lemma find_least (f:nat->Z) B n : B<f n -> exists m,B<f m /\ (m=O \/ f (pred m)<=B).
Proof.
 induction n as [|n IH];intro H;[exists O;split;[exact H|left;reflexivity]|].
 destruct (Z_lt_ge_dec B (f n)) as [L|L];[exact (IH L)|]. exists (S n). split;[exact H|right;cbn [pred];lia].
Qed.
End lin3exf_root.

Module lin3exf_size.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Lemma four_lin k : (6<=k)%nat -> 200*Z.of_nat k+2880<=4^Z.of_nat k.
Proof.
 intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma p_big k : (6<=k)%nat -> 1533*Z.of_nat k+22000<=pK k.
Proof. intro K. pose proof (lin3exd_stop.pK_closed k ltac:(lia)). pose proof (four_lin k K). lia. Qed.
Lemma y_small k : Yq k 20 5<2^(98+2*Z.of_nat k).
Proof.
 rewrite lin3exd_stop.Yq_closed. set (u:=4^Z.of_nat k). assert (U:u=2^(2*Z.of_nat k)) by (unfold u;rewrite Z.pow_mul_r by lia;reflexivity).
 assert (U1:1<=u) by (unfold u;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 rewrite Z.pow_add_r by lia. rewrite <-U. assert (C:2^50*(1479*1021^3)<2^91) by (vm_compute;reflexivity).
 assert (D:87+30*u<=2^7*u) by lia. replace (2^98) with (2^91*2^7) by reflexivity.
 replace (2^50*(1479*1021^3*(87+30*u))) with ((2^50*(1479*1021^3))*(87+30*u)) by ring.
 apply Z.lt_le_trans with (2^91*(87+30*u));[apply Z.mul_lt_mono_pos_r;lia|]. rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact D].
Qed.
End lin3exf_size.

Module lin3exg_edge.
(* Every comparison of the root's value with a fixed fraction n/d of 4^P is a comparison of leading coefficients.
   edge : x = the value at a marker with gain paired^a * L, T an integer with |d T - n 4^P| <= 100 P + 100, 1 <= n, d <= 2000, 2k+300 <= 16a, 16a+18 <=
   pK k. Then
    x <= T <-> d * L * Ex * X <= n * lam1 * 2^32 * 2^(pK k) (X = XR k a, lam1 = lam2 - 1)
   Ex is the leading coefficient of the start mass as a polynomial in w = 2^(pK k) (start_two). The two sides of the right-hand comparison are multiples
   of 2^(16a+50) and never equal (powers of 1021), so they differ by at least 2^(16a+50) (split_gap); the lower order terms are smaller than that. *)
Import Znumtheory lin3e27_geo lin3e38_sz lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist
 lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit lin3w13_rootg lin3e35_kap.
Local Open Scope Z_scope.
Notation lam1 := 68317413375.
Notation mu := (muL lam2).
Notation paired := lin3e697_power.paired.
Notation XR := lin3exf_root.XR.
Definition Ex : Z := 267911425*267911425*255*(2*1024*128*266863875)*163200*4096.
(* The start mass between two terms. *)
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3e38_fin.M2K lin3h15_e504_hist.due upperP vL capital lowD.
Lemma two_ratio x a s M T : 2^64<=x -> a=16*x^4 ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 M=267911425*(267911425+255*267911425*s) ->
 T=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1) ->
 Ex*x^15<=M*T<=Ex*x^15+Ex*x^14.
Proof.
 intros Bx Ha Hs HM HT. assert (x1:18446744073709551616<=x) by exact Bx.
 assert (x2:18446744073709551616*x<=x*x) by (clear - Bx; nia).
 assert (x3:18446744073709551616*(x*x)<=x*(x*x)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (A1:18446744073709551616*x<=a) by (rewrite Ha;replace (x^4) with (x*(x*(x*x))) by ring;nia).
 assert (a2:18446744073709551616*a<=a*a) by (clear - A1 Bx Ha; nia).
 assert (a3:18446744073709551616*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 replace (x^3) with (x*(x*x)) in HT by ring. replace (x^2) with (x*x) in HT by ring.
 set (m0:=267911425*267911425*255*(2*1024*128*266863875)).
 assert (Mu:M<=m0*(a*(a*a))) by (unfold m0;rewrite HM,Hs;lia).
 assert (Ml:m0*(a*(a*a)-a*a)<=M) by (unfold m0;rewrite HM,Hs;lia).
 assert (Tu:T<=163200*(x*(x*x))+8160*(x*x)) by (rewrite HT;lia).
 assert (Tl:163200*(x*(x*x))+8000*(x*x)<=T) by (rewrite HT;lia).
 clear Hs HM HT.
 assert (E15:Ex*x^15=m0*(a*(a*a))*(163200*(x*(x*x)))) by (unfold m0,Ex;rewrite Ha;ring).
 assert (E14:Ex*x^14=m0*(a*(a*a))*(163200*(x*x))) by (unfold m0,Ex;rewrite Ha;ring).
 rewrite E15,E14. assert (M0:0<m0) by reflexivity. clearbody m0. clear E15 E14 Ha Bx.
 assert (a0:0<=a*(a*a)) by nia. assert (ad:0<=a*(a*a)-a*a) by lia.
 split.
 - apply Z.le_trans with (m0*(a*(a*a)-a*a)*(163200*(x*(x*x))+8000*(x*x))).
   + replace (m0*(a*(a*a))*(163200*(x*(x*x)))) with (m0*((a*a)*(x*x)*(a*(163200*x)))) by ring.
     replace (m0*(a*(a*a)-a*a)*(163200*(x*(x*x))+8000*(x*x))) with (m0*((a*a)*(x*x)*((a-1)*(163200*x+8000)))) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[nia|]. (clear - A1 x1; lia).
   + apply Z.mul_le_mono_nonneg;[(clear - A1 M0 a0 a2 a3 x1;nia)|exact Ml|(clear - Tl Tu x1 x3;nia)|exact Tl].
 - apply Z.le_trans with (m0*(a*(a*a))*(163200*(x*(x*x))+8160*(x*x))).
   + assert (0<=T) by (clear - Tl Tu x1 x3; nia). assert (0<=m0*(a*(a*a))) by nia. apply Z.le_trans with (m0*(a*(a*a))*T);[apply Z.mul_le_mono_nonneg_r;assumption|apply Z.mul_le_mono_nonneg_l;assumption].
   + assert (0<=m0*(a*(a*a))) by nia. rewrite <-Z.mul_add_distr_l. apply Z.mul_le_mono_nonneg_l;[assumption|lia].
Qed.
Theorem start_two k : (6<=k)%nat -> exists F,startMass k=Yq k 20 5*F /\ Ex*(2^pK k)^15<=F<=Ex*(2^pK k)^15+Ex*(2^pK k)^14.
Proof.
 intro K. assert (K3:(3<=k)%nat) by lia. pose proof (lin3exf_size.p_big k K) as Pb.
 exists (lin3e224_class.magnify k*(17*(5*Bq k-1))). split;[rewrite (lin3i04_start.start_form k ltac:(lia));ring|].
 refine (two_ratio (2^pK k) (4^Z.of_nat (PK k)) (lin3e224_balance.upperSlope k) (lin3e224_class.magnify k) (17*(5*Bq k-1)) _ _ _ _ _).
 - apply Z.pow_le_mono_r;lia.
 - rewrite base_four,bp_form. reflexivity.
 - unfold lin3e224_balance.upperSlope. rewrite (lin3e38_l1c.FF_A k K3). reflexivity.
 - reflexivity.
 - unfold Bq. cbv zeta. rewrite !lin3e83_law.p2_pow.
   rewrite !Z.pow_add_r by lia. rewrite (Z.mul_comm 3 (pK k)),(Z.mul_comm 2 (pK k)),!Z.pow_mul_r by lia.
   replace (2^pK k*2^2) with (4*2^pK k) by ring. replace ((2^pK k)^2*2^5) with (32*(2^pK k)^2) by ring.
   replace ((2^pK k)^3*2^7) with (128*(2^pK k)^3) by ring. reflexivity.
Qed.
Lemma four_p k : 4^Z.of_nat (upperP k)=2^32*(2^pK k)^16.
Proof. rewrite lin3e224_guard.raised_power,base_four,bp_form. ring. Qed.
Lemma upper_lin k : (6<=k)%nat -> Z.of_nat (upperP k)=16+8*pK k.
Proof.
 intro K. pose proof (lin3exf_size.p_big k K) as Pb. pose proof (four_p k) as E.
 change 4 with (2^2) in E. rewrite <-Z.pow_mul_r in E by lia. rewrite <-Z.pow_mul_r in E by lia. rewrite <-Z.pow_add_r in E by (clear - K Pb;lia).
 apply Z.pow_inj_r in E;lia.
Qed.

(* The two leading sides never meet. *)

Lemma paired_16 : paired=2^16*(1021^2*mu). Proof. reflexivity. Qed.
Lemma split_gap k a L d n : (6<=k)%nat -> 0<=a -> 0<L -> 1<=d -> 1<=n<=2000 -> 16*a+18<=pK k ->
 2^(16*a+50)<=Z.abs (d*L*Ex*XR k a-n*lam1*2^32*2^pK k).
Proof.
 intros K A L0 D N P. set (U:=d*L*Ex*XR k a). set (V:=n*lam1*2^32*2^pK k).
 assert (DU:(2^(16*a+50)*1021^3 | U)).
 { unfold U,lin3exf_root.XR. rewrite lin3exd_stop.Yq_closed,paired_16,Z.pow_mul_l,<-Z.pow_mul_r by lia. rewrite Z.pow_add_r by lia.
   exists (d*L*Ex*(1021^2*mu)^a*(1479*(87+30*4^Z.of_nat k))). ring. }
 destruct (Z.le_gt_cases (2^(16*a+50)) (Z.abs (U-V))) as [H|H];[exact H|exfalso].
 apply lin3ex5_tie.small_multiple in H;[|lia|].
 2:{ apply Z.divide_sub_r;[eapply Z.divide_trans;[|exact DU];exists (1021^3);ring|].
     exists (n*lam1*2^(pK k-(16*a+18))). unfold V. replace (pK k) with (pK k-(16*a+18)+(16*a+18)) at 1 by ring. rewrite Z.pow_add_r by lia.
     replace (16*a+50) with (32+(16*a+18)) by ring. rewrite (Z.pow_add_r 2 32) by lia. ring. }
 assert (E:(1021^3 | 2^(32+pK k)*(n*lam1))).
 { eapply Z.divide_trans;[|assert (Q:U=2^(32+pK k)*(n*lam1)) by (rewrite Z.pow_add_r by lia;unfold V in H;lia);rewrite <-Q;exact DU]. exists (2^(16*a+50)). ring. }
 apply Gauss in E;[|apply Zpow_facts.rel_prime_Zpower;[lia|lia|exact lin3ex5_tie.rel1021]].
 rewrite Z.mul_comm in E. apply Gauss in E;[|apply Zgcd_1_rel_prime;vm_compute;reflexivity].
 apply Z.divide_pos_le in E;[|lia]. change (1021^3) with 1064332261 in E. lia.
Qed.

(* The comparison on numbers; W = w^15, W1 = w^14. *)
Lemma core_edge (Lx:Z) U V J w W W1 g Y F S kap x T d n R del :
 1<=d<=2000 -> 1<=n<=2000 -> 0<w -> 0<W1 -> W=w*W1 -> 0<=g -> 0<Y -> 0<Lx ->
 S=Y*F -> Lx*W<=F<=Lx*W+Lx*W1 -> 0<=kap<=S ->
 lam1*x+kap=g*S -> U=d*g*Lx*Y -> V=n*lam1*2^32*w -> R=2^32*w*W -> Z.abs (d*T-n*R)<=del -> lam1*del<=W ->
 J<=Z.abs (U-V) -> 2000*lam1*2^32+4000*Y*Lx+2<=J -> (x<=T <-> U<=V).
Proof.
 intros D N Wp W1p WE G Yp Lp SE (F1 & F2) (K0 & K1) M UE VE RE TE DE GP JB.
 assert (Wq:0<W) by (rewrite WE;apply Z.mul_pos_pos;assumption).
 assert (T1:n*R-del<=d*T<=n*R+del) by lia.
 assert (Ww:W1<=W) by (clear - D DE G GP JB Lp N T1 UE VE W1p WE Wp Wq Yp; nia).
 assert (VW:V*W=n*lam1*R) by (rewrite VE,RE;ring).
 assert (VW1:V*W1=n*lam1*2^32*W) by (rewrite VE,WE;ring).
 assert (gy:0<=d*g*Y) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (Lo:U*W<=d*(g*S)).
 { rewrite UE,SE. replace (d*(g*(Y*F))) with (d*g*Y*F) by ring. replace (d*g*Lx*Y*W) with (d*g*Y*(Lx*W)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. }
 assert (Hi:d*(g*S)<=U*W+U*W1).
 { rewrite UE,SE. replace (d*(g*(Y*F))) with (d*g*Y*F) by ring. replace (d*g*Lx*Y*W+d*g*Lx*Y*W1) with (d*g*Y*(Lx*W+Lx*W1)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. }
 split.
 - intro X. destruct (Z.le_gt_cases U V) as [H|H];[exact H|exfalso]. assert (H1:V+J<=U) by lia.
   assert (H2:(V+J)*W<=U*W) by (apply Z.mul_le_mono_nonneg_r;(clear - H1 Wq;lia)).
   assert (Ks:d*kap<=4000*Y*Lx*W).
   { apply Z.le_trans with (2000*S);[(clear - D K0 K1; nia)|]. rewrite SE. assert (F<=2*(Lx*W)) by (clear - F2 Ww Lp; nia). replace (4000*Y*Lx*W) with (2000*(Y*(2*(Lx*W)))) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;(clear - H0 Yp;lia). }
   assert (H3:d*(g*S)<=lam1*(d*T)+d*kap) by (rewrite <-M;(clear - D X; nia)).
   assert (H4:(4000*Y*Lx+2)*W<=J*W) by (apply Z.mul_le_mono_nonneg_r;lia).
   clear - DE H H2 H3 H4 Ks Lo RE TE VE W1p WE Wp;lia.
 - intro H. assert (H1:U+J<=V) by lia. destruct (Z.le_gt_cases x T) as [X|X];[exact X|exfalso].
   assert (H2:(U+J)*W<=V*W) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (H3:lam1*(d*T)+lam1<=d*(g*S)) by (rewrite <-M;(clear - D X K0; nia)).
   assert (Jp:0<=J) by (clear - JB Lp Yp; nia).
   assert (H4:U*W1<=V*W1) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (H5:V*W1<=2000*lam1*2^32*W) by (rewrite VW1;apply Z.mul_le_mono_nonneg_r;(clear - GP H1 JB Lp N Wq Yp;lia)).
   assert (H6:(2000*lam1*2^32+2)*W<=J*W) by (apply Z.mul_le_mono_nonneg_r;[lia|(clear - GP H H1 JB Jp Lp VE Yp; nia)]).
   clear - DE GP H1 H2 H3 H4 H5 H6 Hi JB Jp Lp RE T1 TE VE WE Wq Yp;lia.
Qed.

(* The edge theorem. *)
Lemma ex_small : Ex<2^140. Proof. vm_compute. reflexivity. Qed.
Theorem edge k (C m:nat) a L d n T : (6<=k)%nat -> (m<=C)%nat -> 0<=a -> 0<L -> gainAt lam2 C m=paired^a*L ->
 1<=d<=2000 -> 1<=n<=2000 -> 2*Z.of_nat k+300<=16*a -> 16*a+18<=pK k ->
 Z.abs (d*T-n*4^Z.of_nat (upperP k))<=100*Z.of_nat (upperP k)+100 ->
 (valueAt (lowD k 3) (due k 0%nat) C m<=T <-> d*L*Ex*XR k a<=n*lam1*2^32*2^pK k).
Proof.
 intros K J A L0 Gv D N Al Au TE.
 destruct (bottom_ready k K) as [V R]. destruct V as (Dl & _).
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m Dl J) as E. rewrite cap_row,mass_row,lam_row,Gv in E.
 destruct (start_two k K) as (F & SF & FB). pose proof (lin3exf_size.p_big k K) as Pb. pose proof (upper_lin k K) as Ul.
 pose proof (split_gap k a L d n K A L0 ltac:(lia) N Au) as GP.
 pose proof (yq_pos k K) as Y. pose proof (lin3exf_size.y_small k) as Ys. pose proof (four_p k) as FP.
 pose proof (kap_nn k K) as Kn. pose proof (due_nn k K) as Dn. pose proof (start_form k) as SF2.
 assert (w0:0<2^pK k) by (apply Z.pow_pos_nonneg;(first [clear - Al Au K; lia | clear; lia | lia])).
 assert (pw:100*pK k+100<2^(pK k/2)).
 { assert (Q:1000<=pK k/2) by (apply Z.div_le_lower_bound;(first [clear - Al Au K Pb w0; lia | clear; lia | lia])). pose proof (Z.mod_pos_bound (pK k) 2 ltac:(clear;lia)). pose proof (Z.div_mod (pK k) 2 ltac:(clear - H;lia)).
   assert (200*(pK k/2)+300<2^(pK k/2)). { generalize dependent (pK k/2). clear. intros q Q _. replace q with (Z.of_nat (Z.to_nat q)) by lia. assert (H:(1000<=Z.to_nat q)%nat) by lia. revert H. generalize (Z.to_nat q). clear. intros n H.
     induction H as [|n H IH];[vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. } (clear - Al H H1 K Q w0; lia). }
 assert (Pq:0<paired^a) by (apply Z.pow_pos_nonneg;[reflexivity|(clear - A;lia)]).
 refine (core_edge Ex _ _ (2^(16*a+50)) (2^pK k) ((2^pK k)^15) ((2^pK k)^14) (paired^a*L) (Yq k 20 5) F (startMass k) (kap2K k) _ T d n (4^Z.of_nat (upperP k)) (100*Z.of_nat (upperP k)+100)
   D N w0 _ _ _ Y _ SF FB _ E _ eq_refl _ TE _ _ _).
 - apply Z.pow_pos_nonneg;(first [clear - w0; lia | clear; lia | lia]).
 - ring.
 - apply Z.mul_nonneg_nonneg;(first [clear - L0 Pq; lia | clear - Pq; lia | clear - L0; lia | lia]).
 - vm_compute. reflexivity.
 - (clear - Al Au Dn K Kn SF2 w0; lia).
 - unfold lin3exf_root.XR. ring.
 - rewrite FP. ring.
 - rewrite Ul. assert (W2:2^40*(2^(pK k/2))<=(2^pK k)^15).
   { rewrite <-Z.pow_add_r by (try (first [clear - Al Au K w0; lia | clear; lia | lia]);apply Z.div_pos;lia). rewrite <-Z.pow_mul_r by (first [clear - Al Au K w0; lia | clear; lia | lia]). apply Z.pow_le_mono_r;[(clear;lia)|]. pose proof (Z.div_le_upper_bound (pK k) 2 (pK k) ltac:(clear;lia) ltac:((clear - Al Au K w0; lia))). (clear - Al Au K w0; lia). }
   change (2^40) with 1099511627776 in W2. (clear - Al Au K W2 pw w0; lia).
 - exact GP.
 - assert (B1:2^(2*Z.of_nat k+300)<=2^(16*a)) by (apply Z.pow_le_mono_r;(first [clear - Al; lia | clear; lia | lia])).
   assert (B2:2^(16*a+50)=2^50*2^(16*a)) by (rewrite Z.pow_add_r by (first [clear - Al Au K w0; lia | clear; lia | lia]);ring).
   assert (B3:2^(2*Z.of_nat k+300)=2^62*(2^(98+2*Z.of_nat k)*2^140)) by (rewrite <-!Z.pow_add_r by (first [clear - Al Au K w0; lia | clear; lia | lia]);f_equal;ring).
   assert (B4:Yq k 20 5*Ex<=2^(98+2*Z.of_nat k)*2^140) by (apply Z.mul_le_mono_nonneg;[(clear - Y; lia)|(clear - Ys; lia)|vm_compute;discriminate|pose proof ex_small;(clear - H; lia)]).
   assert (B5:2^300<=2^(2*Z.of_nat k+300)) by (apply Z.pow_le_mono_r;(first [clear - Al Au K w0; lia | clear; lia | lia])).
   assert (B6:2000*lam1*2^32+2<=2^300) by (vm_compute;discriminate).
   assert (B7:2^(16*a)*4<=2^50*2^(16*a)) by (clear - B1 B5 w0; lia). change (2^62) with 4611686018427387904 in B3.
   replace (4000*Yq k 20 5*Ex) with (4000*(Yq k 20 5*Ex)) by ring.
   set (H1:=Yq k 20 5*Ex) in *. set (H2:=2^(98+2*Z.of_nat k)*2^140) in *. set (H3:=2^(2*Z.of_nat k+300)) in *. set (H4:=2^(16*a)) in *. set (H5:=2^300) in *. clearbody H1 H2 H3 H4 H5. (clear - B1 B2 B3 B4 B5 B6 w0; lia).
Qed.
End lin3exg_edge.

Module lin3exg_class.
(* The root's date and the root's class at level k >= 6 as exact integer inequalities in A = 2^(pK k) and X = XR k a.
   rwinx : the window of X that fixes the root's date; rwinx_exists: some pair (a, parity) satisfies it;
   date_of_window : then the root's date is 2a + parity.
   The inequalities have no slack and no rounding (they come from lin3exg_edge.edge). V = lam1 2^32 A and U = Ex X are the two leading terms. *)
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product
 lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit lin3w13_rootg lin3e227_upper.
Notation lam1 := 68317413375.
Notation mu := (muL lam2).
Notation paired := lin3e697_power.paired.
Notation XR := lin3exf_root.XR.
Notation Ex := lin3exg_edge.Ex.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3e38_fin.M2K lin3h15_e504_hist.due upperP vL capital lowD tollL rootDate.
Definition rwinx (ev:bool) (A X:Z) : Prop := if ev then lam1*2^32*A<4*Ex*X /\ 4*Ex*X<=lam2*(lam1*2^32*A) else 4*Ex*X<=lam1*2^32*A /\ lam1*2^32*A<4*mu*Ex*X.   

Lemma lam_val : lam2=68317413376. Proof. reflexivity. Qed.
Lemma mu_val : mu=273269653501. Proof. reflexivity. Qed.
Lemma ex_pos : 0<Ex. Proof. reflexivity. Qed.

(* The window: some pair (a, parity) satisfies it. *)
Lemma win_periodx ev A X : 0<A -> 0<X -> rwinx ev A X -> 4*Ex*X<=lam2*(lam1*2^32*A) /\ lam1*2^32*A<4*mu*Ex*X.
Proof.
 intros PA PX. unfold rwinx. assert (Upos:0<Ex*X) by (apply Z.mul_pos_pos;[exact ex_pos|assumption]). set (U:=Ex*X) in *. replace (4*mu*Ex*X) with (4*mu*U) by (unfold U;ring). replace (4*Ex*X) with (4*U) by (unfold U;ring).
 rewrite mu_val,lam_val. clearbody U. destruct ev;lia.
Qed.
Lemma a_range k a ev : (6<=k)%nat -> 0<=a -> rwinx ev (2^pK k) (XR k a) -> 20*Z.of_nat k+290<=a /\ 16*a+18<=pK k.
Proof.
 intros K A0 R. pose proof (lin3exf_size.p_big k K) as Pb. assert (Ap:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 pose proof (win_periodx _ _ _ Ap (lin3exf_root.xr_pos k a K A0) R) as (R1 & R2). clear R. unfold lin3exf_root.XR in *.
 pose proof (yq_pos k K) as Y. pose proof (lin3exf_size.y_small k) as Ys.
 assert (Pm:paired^a<=2^(74*a)) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (Pl:2^(73*a)<=paired^a) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (P0:0<2^(73*a)) by (apply Z.pow_pos_nonneg;lia).
 assert (Al:20*Z.of_nat k+290<=a).
 { assert (H:2^pK k<2^(182+(74*a+(98+2*Z.of_nat k)))).
   { rewrite !(Z.pow_add_r 2) by (first [clear - A0 K Pb; lia | clear; lia | clear - K Pb; lia | lia]). set (Q:=paired^a) in *. set (y:=Yq k 20 5) in *.
     assert (C:4*mu*Ex<2^182) by (vm_compute;reflexivity).
     assert (S3:Q*y<=2^(74*a)*(2^98*2^(2*Z.of_nat k))) by (rewrite <-Z.pow_add_r by (clear; lia);apply Z.mul_le_mono_nonneg;(first [clear - A0 C Pm Q Y Ys y; lia | clear - A0 C Q; lia | clear - Pm Q; lia | clear - Y y; lia | clear - Ys y; lia | lia])).
     assert (S4:4*mu*Ex*(Q*y)<=2^182*(Q*y)) by (apply Z.mul_le_mono_nonneg_r;[(clear - A0 C K Pb Q Y y; nia)|(clear - C; lia)]).
     assert (S5:2^182*(Q*y)<=2^182*(2^(74*a)*(2^98*2^(2*Z.of_nat k)))) by (apply Z.mul_le_mono_nonneg_l;[(clear;lia)|exact S3]).
     clear - A0 C K Pb Q R2 S4 S5 Y y;lia. }
   apply Z.pow_lt_mono_r_iff in H;(clear - A0 H K Pb;lia). }
 split;[exact Al|].
 assert (H:2^(73*a)<=2^(104+pK k)).
 { rewrite Z.pow_add_r by lia. set (Q:=paired^a) in *. set (y:=Yq k 20 5) in *. pose proof ex_pos as E.
   assert (Qy:Q<=Q*y) by (rewrite <-(Z.mul_1_r Q) at 1;apply Z.mul_le_mono_nonneg_l;(clear - A0 Al E K Pb Q Y y;lia)). assert (S1:Q<=4*Ex*(Q*y)) by (assert (1*(Q*y)<=4*Ex*(Q*y)) by (apply Z.mul_le_mono_nonneg_r;(clear - A0 Al E K Pb Q Y y;lia));(clear - Al H K Pb Q Qy y;lia)). assert (C:lam2*(lam1*2^32)<=2^104) by (vm_compute;discriminate).
   assert (S2:lam2*(lam1*2^32)*2^pK k<=2^104*2^pK k) by (apply Z.mul_le_mono_nonneg_r;(clear - Ap C;lia)). clear - Al K Pb Pl Q R1 S1 S2 y;lia. }
 apply Z.pow_le_mono_r_iff in H;(clear - H K Pb;lia).
Qed.
Theorem rwinx_exists k : (6<=k)%nat -> exists a ev,2<=a /\ rwinx ev (2^pK k) (XR k a).
Proof.
 intro K. pose proof (lin3exf_size.p_big k K) as Pb. set (A:=2^pK k). assert (PA:0<A) by (apply Z.pow_pos_nonneg;lia). pose proof ex_pos as E.
 set (f:=fun n:nat=>4*mu*Ex*XR k (Z.of_nat n)). set (B:=lam1*2^32*A).
 assert (Up:B<f (Z.to_nat (pK k))).
 { unfold f,B,A,lin3exf_root.XR. rewrite Z2Nat.id by lia. pose proof (yq_pos k K) as Y.
   assert (L1:2^pK k<=paired^pK k) by (apply Z.pow_le_mono_l;vm_compute;split;discriminate).
   assert (C:lam1*2^32<4*mu*Ex) by (vm_compute;reflexivity). set (Q:=paired^pK k) in *. set (y:=Yq k 20 5) in *. fold A in L1.
   assert (S1:lam1*2^32*A<4*mu*Ex*A) by (apply Z.mul_lt_mono_pos_r;assumption). assert (S2:A<=Q*y) by nia.
   assert (S3:4*mu*Ex*A<=4*mu*Ex*(Q*y)) by (apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact S2]). fold A. lia. }
 destruct (lin3exf_root.find_least f B _ Up) as (m & H1 & H2).
 assert (Mo:forall n,f n<=f (S n)).
 { intro n. unfold f. rewrite Nat2Z.inj_succ,<-Z.add_1_r,lin3exf_root.xr_succ by lia. pose proof (lin3exf_root.xr_pos k (Z.of_nat n) K ltac:(lia)).
   apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|]. assert (1<=paired) by (vm_compute;discriminate). nia. }
 assert (Lo:f 1%nat<=B).
 { unfold f,B,A,lin3exf_root.XR. change (Z.of_nat 1) with 1. rewrite Z.pow_1_r. pose proof (lin3exf_size.y_small k) as Ys. pose proof (yq_pos k K) as Y.
   assert (C:4*mu*Ex*paired<=2^258) by (vm_compute;discriminate).
   assert (S1:4*mu*Ex*paired*Yq k 20 5<=2^258*2^(98+2*Z.of_nat k)) by (apply Z.mul_le_mono_nonneg;[vm_compute;discriminate|exact C|(clear - Y; lia)|(clear - Ys; lia)]).
   rewrite <-Z.pow_add_r in S1 by (first [clear - K Pb; lia | clear; lia | lia]). assert (S2:2^(258+(98+2*Z.of_nat k))<=2^pK k) by (apply Z.pow_le_mono_r;(first [clear - K Pb; lia | clear; lia | lia])).
   replace (4*mu*Ex*(paired*Yq k 20 5)) with (4*mu*Ex*paired*Yq k 20 5) by ring. fold A in S2 |- *. (clear - A E K Pb S1 S2; lia). }
 assert (M2:(2<=m)%nat).
 { destruct m as [|[|m]];[pose proof (Mo O);lia|lia|lia]. }
 destruct H2 as [H2|H2];[lia|]. replace (pred m) with (Z.to_nat (Z.of_nat m-1)) in H2 by lia. unfold f in H1,H2. rewrite Z2Nat.id in H2 by lia.
 pose proof (lin3exf_root.xr_succ k (Z.of_nat m-1) ltac:(lia)) as S. replace (Z.of_nat m-1+1) with (Z.of_nat m) in S by ring.
 exists (Z.of_nat m). destruct (Z_lt_ge_dec B (4*Ex*XR k (Z.of_nat m))) as [G|G].
 - exists true. split;[lia|]. unfold rwinx. split;[exact G|]. rewrite S,lin3exf_root.paired_val. fold A B.
   replace (4*Ex*(lam2*mu*XR k (Z.of_nat m-1))) with (lam2*(4*mu*Ex*XR k (Z.of_nat m-1))) by ring. apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact H2].
 - exists false. split;[lia|]. unfold rwinx. fold A B. lia.
Qed.

(* The date. *)
Lemma m2_near k : Z.abs (4*lin3e38_fin.M2K k-1*4^Z.of_nat (upperP k))<=100*Z.of_nat (upperP k)+100.
Proof.
 rewrite m2_form. set (B:=4^Z.of_nat (upperP k)). set (p:=Z.of_nat (upperP k)). assert (0<=p) by (unfold p;lia). clearbody B p.
 pose proof (Z.div_mod (B-(12*p+16)) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (B-(12*p+16)) 4 ltac:(lia)). lia.
Qed.
Lemma limit_edge k C a L : (6<=k)%nat -> 0<=a -> 0<L -> increase C=paired^a*L -> 2*Z.of_nat k+300<=16*a -> 16*a+18<=pK k ->
 (rootLimit k C <-> 4*L*Ex*XR k a<=1*lam1*2^32*2^pK k).
Proof.
 intros K A L0 G R1 R2. assert (J:(lin3e259_index.markerAt 2 C<=C)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod_eq C 2). lia. }
 rewrite <-(lin3exg_edge.edge k C _ a L 4 1 (lin3e38_fin.M2K k) K J A L0 G ltac:(lia) ltac:(lia) R1 R2 (m2_near k)).
 rewrite (full_limit k C). destruct (bottom_ready k K) as [V _]. destruct V as (D & _).
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C _ D J) as E. rewrite cap_row,mass_row,lam_row in E.
 change (gainAt lam2 C (lin3e259_index.markerAt 2 C)) with (increase C) in E. rewrite <-E,limit_form. clear. lia.
Qed.
Theorem date_of_window k a ev : (6<=k)%nat -> 0<=a -> rwinx ev (2^pK k) (XR k a) -> rootDate k=Z.to_nat (2*a+(if ev then 0 else 1)).
Proof.
 intros K A W. destruct (a_range k a ev K A W) as (R1 & R2). set (n:=Z.to_nat a).
 pose proof (lin3e697_power.paid_pair n) as (I1 & I2). pose proof (lin3e697_power.paid_pair (n-1)) as (_ & I3).
 replace (Z.of_nat n) with a in I1,I2 by (clear - K R1 R2 n;lia). replace (Z.of_nat (n-1)) with (a-1) in I3 by (clear - K R1 R2 n;lia). unfold rwinx in W. destruct ev.
 - replace (Z.to_nat (2*a+0)) with (S (S (2*(n-1)))) by (clear - K R1 R2 n;lia). apply (date_between k _ K).
   + rewrite (limit_edge k _ (a-1) mu K ltac:(lia) ltac:(reflexivity) I3 ltac:(lia) ltac:(lia)). destruct W as (_ & W).
     pose proof (lin3exf_root.xr_succ k (a-1) ltac:(lia)) as S. replace (a-1+1) with a in S by ring. rewrite S,lin3exf_root.paired_val in W.
     apply (Z.mul_le_mono_pos_l _ _ lam2 ltac:(reflexivity)). replace (lam2*(4*mu*Ex*XR k (a-1))) with (4*Ex*(lam2*mu*XR k (a-1))) by ring. replace (lam2*(1*lam1*2^32*2^pK k)) with (lam2*(lam1*2^32*2^pK k)) by ring. exact W.
   + replace (S (S (2*(n-1)))) with (2*n)%nat by (clear - K R1 R2 n;lia). rewrite (limit_edge k _ a 1 K A ltac:(clear;lia) ltac:(rewrite I1;ring) ltac:(clear - K R1 R2;lia) R2). destruct W as (W & _). lia.
 - replace (Z.to_nat (2*a+1)) with (S (2*n)) by (clear - K R1 R2 n;lia). apply (date_between k _ K).
   + rewrite (limit_edge k _ a 1 K A ltac:(lia) ltac:(rewrite I1;ring) ltac:(lia) R2). destruct W as (W & _). lia.
   + rewrite (limit_edge k _ a mu K A ltac:(reflexivity) I2 ltac:(lia) R2). destruct W as (_ & W). lia.
Qed.
End lin3exg_class.

Module lin3xx0_root.
(* Pure integers behind lin3xx0_contact. If 2^V divides 3 x + 1192 4^k + 23, with 3P = 184 4^k - 40, then
   below_far : |3 (15 A - 512 4^P) + 38400 4^k + 7860| >= 2^V (A = 12P+16+4x);
   toll_far : |3 (toll - x) - 640 4^k - 123| >= 2^V (3 toll = 8 4^(P+1) - 20 - 9P).
   So x is far from the two thin sets at 15 A = 512 4^P and at the toll. *)
Import Znumtheory.
Local Open Scope Z_scope.
Lemma pow4_two n : 0<=n -> 4^n=2^(2*n).
Proof. intro N. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma div_pow2 v e c : 0<=v<=e -> (2^v | c*2^e).
Proof. intro H. apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. exact H. Qed.
Lemma odd_rel v m : 0<=v -> Z.odd m=true -> rel_prime (2^v) m.
Proof.
 intros V O. apply rel_prime_sym. apply Zpow_facts.rel_prime_Zpower_r;[exact V|]. apply Zgcd_1_rel_prime.
 rewrite Z.gcd_comm,<-Z.gcd_mod by lia. rewrite Zmod_odd,O. reflexivity.
Qed.
Lemma four_mod5 n : 0<=n -> 4^n mod 5=1 \/ 4^n mod 5=4.
Proof.
 revert n. apply natlike_ind;[left;reflexivity|]. intros m M IH. rewrite Z.pow_succ_r by exact M. rewrite Z.mul_mod by discriminate.
 destruct IH as [-> | ->];[right|left];reflexivity.
Qed.
Lemma four_mod3 n : 0<=n -> 4^n mod 3=1.
Proof.
 revert n. apply natlike_ind;[reflexivity|]. intros m M IH. rewrite Z.pow_succ_r by exact M. rewrite Z.mul_mod by discriminate. rewrite IH. reflexivity.
Qed.

(* ---- pure integers *)
Theorem below_far V k P x : 0<=V -> 0<=P -> V<=2*P+9 -> 0<=k -> 3*P=184*4^k-40 -> (2^V | 3*x+1192*4^k+23) ->
 2^V<=Z.abs (3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860).
Proof.
 intros V0 P0 VP K0 HP D. set (E:=3*x+1192*4^k+23) in *.
 replace (3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860) with (60*E-1536*4^P) by (unfold E;lia).
 destruct (Z.le_gt_cases (2^V) (Z.abs (60*E-1536*4^P))) as [H|H];[exact H|exfalso].
 apply lin3ex5_tie.small_multiple in H;[|exact V0|].
 - pose proof (four_mod5 P P0) as M. pose proof (Z.div_mod (4^P) 5 ltac:(discriminate)) as Q. destruct M as [M|M];rewrite M in Q;lia.
 - apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D|]. rewrite pow4_two by exact P0.
   replace (1536*2^(2*P)) with (3*2^(2*P+9)) by (rewrite Z.pow_add_r by lia;change (2^9) with 512;ring). apply div_pow2. lia.
Qed.
Theorem toll_far V k P x tl : 0<=V -> 0<=P -> V<=2*P+5 -> 0<=k -> 3*P=184*4^k-40 -> 3*tl=8*4^(P+1)-20-9*P -> (2^V | 3*x+1192*4^k+23) ->
 2^V<=Z.abs (3*(tl-x)-640*4^k-123).
Proof.
 intros V0 P0 VP K0 HP HT D. set (E:=3*x+1192*4^k+23) in *.
 replace (3*(tl-x)-640*4^k-123) with (8*4^(P+1)-E) by (unfold E;lia).
 destruct (Z.le_gt_cases (2^V) (Z.abs (8*4^(P+1)-E))) as [H|H];[exact H|exfalso].
 apply lin3ex5_tie.small_multiple in H;[|exact V0|].
 - pose proof (four_mod3 (P+1) ltac:(lia)) as M1. pose proof (four_mod3 k K0) as M2.
   pose proof (Z.div_mod (4^(P+1)) 3 ltac:(discriminate)) as Q1. pose proof (Z.div_mod (4^k) 3 ltac:(discriminate)) as Q2.
   rewrite M1 in Q1. rewrite M2 in Q2. unfold E in H. lia.
 - apply Z.divide_sub_r;[|exact D]. rewrite pow4_two by lia.
   replace (8*2^(2*(P+1))) with (1*2^(2*P+5)) by (rewrite (Z.pow_add_r 2 (2*P)) by lia;rewrite (Z.mul_add_distr_l 2 P 1),(Z.pow_add_r 2 (2*P)) by lia;change (2^5) with 32;change (2^(2*1)) with 4;ring). apply div_pow2. lia.
Qed.
End lin3xx0_root.
