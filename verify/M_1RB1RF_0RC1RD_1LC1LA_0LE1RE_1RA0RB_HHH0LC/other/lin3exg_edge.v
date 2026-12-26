From L3 Require lin3e83_law lin3e224_balance lin3e224_class lin3e224_guard lin3e35_kap lin3e38_l1c lin3w22_mid lin3w13_rootg lin3exf_size lin3exf_root lin3exd_stop lin3e697_power lin3h78_wide.
From Coq Require Import Arith List ZArith NArith Lia Znumtheory.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit.
From L3 Require Import lin3w13_rootg lin3e35_kap.
From L3 Require lin3i04_start lin3ex5_tie.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exg_edge (exploration).  EVERY COMPARISON OF THE ROOT'S VALUE WITH A FIXED FRACTION n/d OF 4^P IS EXACTLY A COMPARISON OF LEADING COEFFICIENTS, FOR EVERY k >= 7:
     edge : x = the value at a marker with gain paired^a * L, T an integer with |d T - n 4^P| <= 100 P + 100, 1 <= n, d <= 2000, 2k+300 <= 16a, 16a+18 <= p_k:
            x <= T  <->  d * L * Ex * X <= n * lam1 * 2^32 * 2^p_k          (X = paired^a * Y_k, lam1 = lam2 - 1)
   Ex = leading coefficient of startMass k / Y_k as a polynomial in w = 2^p_k (start_two: Ex w^15 <= startMass/Y <= Ex w^15 + Ex w^14).
   The two sides of the right hand comparison are multiples of 2^(16a+50) and never equal (powers of 1021), so they differ by 2^(16a+50) at least (split_gap);
   the lower order terms of startMass, T and kap are smaller than that.  No statement about the machine. *)
Notation lam1 := 68317413375.
Notation mu := (muL lam2).
Notation paired := lin3e697_power.paired.
Notation XR := lin3exf_root.XR.
Definition Ex : Z := 267911425*267911425*255*(2*1024*128*266863875)*163200*4096.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3e38_fin.M2K due upperP vL capital lowD.

(* ---- 1. the start mass between two terms *)
Lemma two_ratio x a s M T : 2^64<=x -> a=16*x^4 ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 M=267911425*(267911425+255*267911425*s) ->
 T=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1) ->
 Ex*x^15<=M*T<=Ex*x^15+Ex*x^14.
Proof.
 intros Bx Ha Hs HM HT. assert (x1:18446744073709551616<=x) by exact Bx.
 assert (x2:18446744073709551616*x<=x*x) by nia.
 assert (x3:18446744073709551616*(x*x)<=x*(x*x)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (A1:18446744073709551616*x<=a) by (rewrite Ha;replace (x^4) with (x*(x*(x*x))) by ring;nia).
 assert (a2:18446744073709551616*a<=a*a) by nia.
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
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[nia|]. lia.
   + apply Z.mul_le_mono_nonneg;[nia|exact Ml|nia|exact Tl].
 - apply Z.le_trans with (m0*(a*(a*a))*(163200*(x*(x*x))+8160*(x*x))).
   + assert (0<=T) by nia. assert (0<=m0*(a*(a*a))) by nia. apply Z.le_trans with (m0*(a*(a*a))*T);[apply Z.mul_le_mono_nonneg_r;assumption|apply Z.mul_le_mono_nonneg_l;assumption].
   + assert (0<=m0*(a*(a*a))) by nia. rewrite <-Z.mul_add_distr_l. apply Z.mul_le_mono_nonneg_l;[assumption|lia].
Qed.
Theorem start_two k : (7<=k)%nat -> exists F,startMass k=Yq k 20 5*F /\ Ex*(2^pK k)^15<=F<=Ex*(2^pK k)^15+Ex*(2^pK k)^14.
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
Lemma upper_lin k : (7<=k)%nat -> Z.of_nat (upperP k)=16+8*pK k.
Proof.
 intro K. pose proof (lin3exf_size.p_big k K) as Pb. pose proof (four_p k) as E.
 change 4 with (2^2) in E. rewrite <-Z.pow_mul_r in E by lia. rewrite <-Z.pow_mul_r in E by lia. rewrite <-Z.pow_add_r in E by lia.
 apply Z.pow_inj_r in E;lia.
Qed.

(* ---- 2. the two leading sides never meet *)
Lemma lam2_16 : lam2=2^16*1021^2. Proof. reflexivity. Qed.
Lemma paired_16 : paired=2^16*(1021^2*mu). Proof. reflexivity. Qed.
Lemma split_gap k a L d n : (7<=k)%nat -> 0<=a -> 0<L -> 1<=d -> 1<=n<=2000 -> 16*a+18<=pK k ->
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

(* ---- 3. the comparison on numbers.  W = w^15, W1 = w^14 *)
Lemma core_edge (Lx:Z) U V J w W W1 g Y F S kap x T d n R del :
 1<=d<=2000 -> 1<=n<=2000 -> 0<w -> 0<W1 -> W=w*W1 -> 0<=g -> 0<Y -> 0<Lx ->
 S=Y*F -> Lx*W<=F<=Lx*W+Lx*W1 -> 0<=kap<=S ->
 lam1*x+kap=g*S -> U=d*g*Lx*Y -> V=n*lam1*2^32*w -> R=2^32*w*W -> Z.abs (d*T-n*R)<=del -> lam1*del<=W ->
 J<=Z.abs (U-V) -> 2000*lam1*2^32+4000*Y*Lx+2<=J -> (x<=T <-> U<=V).
Proof.
 intros D N Wp W1p WE G Yp Lp SE (F1 & F2) (K0 & K1) M UE VE RE TE DE GP JB.
 assert (Wq:0<W) by (rewrite WE;apply Z.mul_pos_pos;assumption).
 assert (T1:n*R-del<=d*T<=n*R+del) by lia.
 assert (Ww:W1<=W) by nia.
 assert (VW:V*W=n*lam1*R) by (rewrite VE,RE;ring).
 assert (VW1:V*W1=n*lam1*2^32*W) by (rewrite VE,WE;ring).
 assert (gy:0<=d*g*Y) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (Lo:U*W<=d*(g*S)).
 { rewrite UE,SE. replace (d*(g*(Y*F))) with (d*g*Y*F) by ring. replace (d*g*Lx*Y*W) with (d*g*Y*(Lx*W)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. }
 assert (Hi:d*(g*S)<=U*W+U*W1).
 { rewrite UE,SE. replace (d*(g*(Y*F))) with (d*g*Y*F) by ring. replace (d*g*Lx*Y*W+d*g*Lx*Y*W1) with (d*g*Y*(Lx*W+Lx*W1)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. }
 split.
 - intro X. destruct (Z.le_gt_cases U V) as [H|H];[exact H|exfalso]. assert (H1:V+J<=U) by lia.
   assert (H2:(V+J)*W<=U*W) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (Ks:d*kap<=4000*Y*Lx*W).
   { apply Z.le_trans with (2000*S);[nia|]. rewrite SE. assert (F<=2*(Lx*W)) by nia. replace (4000*Y*Lx*W) with (2000*(Y*(2*(Lx*W)))) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;lia. }
   assert (H3:d*(g*S)<=lam1*(d*T)+d*kap) by (rewrite <-M;nia).
   assert (H4:(4000*Y*Lx+2)*W<=J*W) by (apply Z.mul_le_mono_nonneg_r;lia).
   lia.
 - intro H. assert (H1:U+J<=V) by lia. destruct (Z.le_gt_cases x T) as [X|X];[exact X|exfalso].
   assert (H2:(U+J)*W<=V*W) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (H3:lam1*(d*T)+lam1<=d*(g*S)) by (rewrite <-M;nia).
   assert (Jp:0<=J) by nia.
   assert (H4:U*W1<=V*W1) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (H5:V*W1<=2000*lam1*2^32*W) by (rewrite VW1;apply Z.mul_le_mono_nonneg_r;lia).
   assert (H6:(2000*lam1*2^32+2)*W<=J*W) by (apply Z.mul_le_mono_nonneg_r;[lia|nia]).
   lia.
Qed.

(* ---- 4. the edge theorem *)
Lemma ex_small : Ex<2^140. Proof. vm_compute. reflexivity. Qed.
Theorem edge k (C m:nat) a L d n T : (7<=k)%nat -> (m<=C)%nat -> 0<=a -> 0<L -> gainAt lam2 C m=paired^a*L ->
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
 assert (w0:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 assert (pw:100*pK k+100<2^(pK k/2)).
 { assert (Q:1000<=pK k/2) by (apply Z.div_le_lower_bound;lia). pose proof (Z.mod_pos_bound (pK k) 2 ltac:(lia)). pose proof (Z.div_mod (pK k) 2 ltac:(lia)).
   assert (200*(pK k/2)+300<2^(pK k/2)). { generalize dependent (pK k/2). clear. intros q Q _. replace q with (Z.of_nat (Z.to_nat q)) by lia. assert (H:(1000<=Z.to_nat q)%nat) by lia. revert H. generalize (Z.to_nat q). clear. intros n H.
     induction H as [|n H IH];[vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. } lia. }
 assert (Pq:0<paired^a) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
 refine (core_edge Ex _ _ (2^(16*a+50)) (2^pK k) ((2^pK k)^15) ((2^pK k)^14) (paired^a*L) (Yq k 20 5) F (startMass k) (kap2K k) _ T d n (4^Z.of_nat (upperP k)) (100*Z.of_nat (upperP k)+100)
   D N w0 _ _ _ Y _ SF FB _ E _ eq_refl _ TE _ _ _).
 - apply Z.pow_pos_nonneg;lia.
 - ring.
 - apply Z.mul_nonneg_nonneg;lia.
 - vm_compute. reflexivity.
 - lia.
 - unfold lin3exf_root.XR. ring.
 - rewrite FP. ring.
 - rewrite Ul. assert (W2:2^40*(2^(pK k/2))<=(2^pK k)^15).
   { rewrite <-Z.pow_add_r by (try lia;apply Z.div_pos;lia). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|]. pose proof (Z.div_le_upper_bound (pK k) 2 (pK k) ltac:(lia) ltac:(lia)). lia. }
   change (2^40) with 1099511627776 in W2. lia.
 - exact GP.
 - assert (B1:2^(2*Z.of_nat k+300)<=2^(16*a)) by (apply Z.pow_le_mono_r;lia).
   assert (B2:2^(16*a+50)=2^50*2^(16*a)) by (rewrite Z.pow_add_r by lia;ring).
   assert (B3:2^(2*Z.of_nat k+300)=2^62*(2^(98+2*Z.of_nat k)*2^140)) by (rewrite <-!Z.pow_add_r by lia;f_equal;ring).
   assert (B4:Yq k 20 5*Ex<=2^(98+2*Z.of_nat k)*2^140) by (apply Z.mul_le_mono_nonneg;[lia|lia|vm_compute;discriminate|pose proof ex_small;lia]).
   assert (B5:2^300<=2^(2*Z.of_nat k+300)) by (apply Z.pow_le_mono_r;lia).
   assert (B6:2000*lam1*2^32+2<=2^300) by (vm_compute;discriminate).
   assert (B7:2^(16*a)*4<=2^50*2^(16*a)) by lia. change (2^62) with 4611686018427387904 in B3.
   replace (4000*Yq k 20 5*Ex) with (4000*(Yq k 20 5*Ex)) by ring.
   set (H1:=Yq k 20 5*Ex) in *. set (H2:=2^(98+2*Z.of_nat k)*2^140) in *. set (H3:=2^(2*Z.of_nat k+300)) in *. set (H4:=2^(16*a)) in *. set (H5:=2^300) in *. clearbody H1 H2 H3 H4 H5. lia.
Qed.
