(* lin3xt1_lnum: THE CONTACT OF THE LINE'S OCCUPIED ROOT AT C = 2a+1, FROM NUMBERS, level k a variable.  highT = the HIGH band (8 X + 3 P + 12 <= A, contact <= 4 X); bandT = Low (lin3w48_c_x40_num.occT) or High.
   Two comparisons of cheap floats, as occT.  High twins, over the line's own start mass, of lin3w43_contact.contact_over / contact_under. *)
From L3 Require lin3e38_fin lin3e9_unit lin3e669_align lin3e772_index lin3e773_lower lin3e92_inv lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h68_root lin3h70_root lin3i04_start lin3i20_start lin3w08_occ lin3w08_root lin3w08_start lin3w13_rootg lin3w22_mid lin3w48_c_x40_num lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3y01g_cap lin3xt1_lscan.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_lvl lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e547_product lin3e573_order lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq startMass limitMass startMassL root_power base_power kap2K lin3e9_unit.AP lin3i04_start.N1 lin3i04_start.N2 lin3i20_start.cL20 lin3e38_fin.M2K upperP vL lowD valueAt.
Notation contactL := lin3w08_occ.contactL.
Lemma start_low k : (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 -> lin3i20_start.cL20*4096*Yq k 17 4*base_power k^16<=startMassL true k*base_power k.
Proof.
 intros K P64 Y. assert (K6:(6<=k)%nat) by lia. assert (K3:(3<=k)%nat) by lia. rewrite (lin3w08_root.line_start k K6).
 assert (B:0<base_power k) by (rewrite lin3w13_rootg.bp_form;apply Z.pow_pos_nonneg;lia).
 assert (LL:lin3i20_start.cL20*4096*base_power k^15<=lin3e224_class.magnify k*(17*(5*Bq k-1))).
 { pose proof (lin3i20_start.sharp_start k K6 P64) as [A _]. rewrite (lin3i04_start.start_form k K6) in A.
   assert (Y2:0<Yq k 20 5) by (apply lin3e92_inv.Yq_pos;[exact K3|lia|unfold lin3e92_inv.expOK;lia]).
   revert A. generalize (lin3e224_class.magnify k*(17*(5*Bq k-1))). intros mt A.
   apply (Z.mul_le_mono_pos_r _ _ (Yq k 20 5*base_power k) ltac:(apply Z.mul_pos_pos;assumption)).
   replace (base_power k^16) with (base_power k^15*base_power k) in A by ring.
   replace (lin3i20_start.cL20*4096*base_power k^15*(Yq k 20 5*base_power k)) with (lin3i20_start.cL20*4096*Yq k 20 5*(base_power k^15*base_power k)) by ring.
   replace (mt*(Yq k 20 5*base_power k)) with (mt*Yq k 20 5*base_power k) by ring. exact A. }
 replace (lin3i20_start.cL20*4096*Yq k 17 4*base_power k^16) with (lin3i20_start.cL20*4096*base_power k^15*(Yq k 17 4*base_power k)) by ring.
 rewrite <-(Z.mul_assoc _ (Yq k 17 4)). apply Z.mul_le_mono_nonneg_r;[|exact LL]. apply Z.mul_nonneg_nonneg;apply Z.lt_le_incl;assumption.
Qed.
Theorem contact_overL k C : (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 ->
 301*lam2*2^32*base_power k<=150*(increase C*(lin3i20_start.cL20*4096*Yq k 17 4)) ->
 8*4^Z.of_nat (upperP k)+3*Z.of_nat (upperP k)+12<=12*Z.of_nat (upperP k)+16+4*contactL k C.
Proof.
 intros K P Y H. pose proof (lin3w08_occ.contact_mass k C K) as E. pose proof (lin3w08_occ.increase_n C) as G0.
 pose proof (start_low k K P Y) as S. pose proof (proj2 (lin3i20_start.sharp_start k ltac:(lia) P)) as Er. rewrite lin3w13_rootg.rp_form in Er.
 assert (B:0<base_power k) by (rewrite lin3w13_rootg.bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:301*lam2*(2^32*base_power k^16)<=150*(increase C*startMassL true k)).
 { clear E Er. set (I:=increase C) in *. clearbody I. set (m0:=startMassL true k) in *. clearbody m0.
   set (y:=lin3i20_start.cL20*4096*Yq k 17 4) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (301*lam2*(2^32*x^16)*x) with (301*lam2*2^32*x*(x^15*x)) by ring.
   replace (150*(I*m0)*x) with (150*(I*(m0*x))) by ring.
   replace (150*(I*y)*(x^15*x)) with (150*(I*y*(x^15*x))) in H1 by ring. lia. }
 rewrite <-Er,<-E,lin3w13_rootg.cap_form in M. clear E H S Er.
 pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w08_occ.limit_form in A. pose proof (lin3w13_rootg.kap_nn k K) as Bk.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite lin3w13_rootg.m2_form in A.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv. unfold lam2 in M.
 revert A Bk M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (contactL k C). clear. intros. lia.
Qed.
Lemma part_massL k G a b : (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 -> 0<=G -> 0<=a -> 0<b -> (a*G+b)*(Yq k 17 4*lin3i04_start.N1)<=b*(lin3i04_start.N2*base_power k) -> a*G*startMassL true k<=b*limitMass k.
Proof.
 intros K P Y N A0 B0 H. pose proof (Z.div_mod (a*G+b) b ltac:(lia)) as D. pose proof (Z.mod_pos_bound (a*G+b) b B0) as M.
 set (I:=(a*G+b)/b) in *. assert (GI:a*G<=b*I) by lia.
 assert (I0:0<=I) by (apply Z.div_pos;[pose proof (Z.mul_nonneg_nonneg _ _ A0 N);lia|exact B0]).
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y)|exact n1_nn]).
 assert (T:I*Yq k 17 4*lin3i04_start.N1<=lin3i04_start.N2*base_power k).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ b B0)). refine (Z.le_trans _ _ _ _ H).
   replace (b*(I*Yq k 17 4*lin3i04_start.N1)) with (b*I*(Yq k 17 4*lin3i04_start.N1)) by ring. apply Z.mul_le_mono_nonneg_r;[exact YN|lia]. }
 pose proof (lin3w08_start.sharp_seed k I (Yq k 17 4) ltac:(lia) P I0 Y T) as S. rewrite <-(lin3w08_root.line_start k ltac:(lia)) in S.
 pose proof (Z.lt_le_incl _ _ (start_positive true k ltac:(lia))) as S0.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ S0 GI) as Q. pose proof (Z.mul_le_mono_nonneg_l _ _ b (Z.lt_le_incl _ _ B0) S) as R. rewrite Z.mul_assoc in R. exact (Z.le_trans _ _ _ Q R).
Qed.
Theorem contact_underL k C : (7<=k)%nat -> 1000*increase C*startMassL true k<=15999*limitMass k -> 12*Z.of_nat (upperP k)+16+4*contactL k C<=16*4^Z.of_nat (upperP k).
Proof.
 intros K M. rewrite <-Z.mul_assoc,<-(lin3w08_occ.contact_mass k C K),lin3w13_rootg.cap_form in M.
 pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w08_occ.limit_form in A,M. pose proof (lin3w13_rootg.kap_nn k K) as B.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite lin3w13_rootg.m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (contactL k C). clear. intros. lia.
Qed.
(* the shape of the date: paid before, over the limit at it, contact in the retry band and at most 4 X *)
Definition bandFacts (k a:nat) : Prop :=
 (forall Q,(Q<S (2*a))%nat -> @rootLimit true k Q) /\ ~ @rootLimit true k (S (2*a)) /\ lin3e773_lower.retryPrice (lowD k 3) (contactL k (S (2*a))) /\ contactL k (S (2*a))<=4*4^Z.of_nat (upperP k).
Definition highT (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& leZ (pairU a (1001*(muL lam2*(Yq k 17 4*lin3i04_start.N1)))) (baseD k (15999*lin3i04_start.N2)) &&&
 leZ (baseU k (301*lam2*2^32)) (pairD a (150*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Definition bandT (k:nat) (a:Z) : bool := if lin3w48_c_x40_num.occT k a then true else highT k a.
Lemma contact_nn k C : (7<=k)%nat -> 0<=contactL k C.
Proof.
 intro K. destruct (lin3h70_root.bottom_readyL true k K) as [V _]. pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) V (lin3w08_occ.marker_half C)) as F.
 pose proof (proj1 V) as (_ & _ & _ & LO & _). exact (Z.le_trans _ _ _ LO F).
Qed.
Theorem high_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> highT k A=true -> bandFacts k a.
Proof.
 intros K EA T. unfold highT in T. repeat rewrite lazy_and in T. destruct T as (((Se & A1) & U) & O). apply Z.leb_le in A1.
 destruct (seed_ok k Se) as (P64 & Y17 & _). assert (A0:0<=A) by (clear - A1;lia).
 assert (PP:1<=paired^A) by (pose proof (Z.pow_pos_nonneg paired A eq_refl A0) as X;clear - X;lia).
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y17)|exact n1_nn]).
 assert (CZ:0<=150*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4))).
 { apply Z.mul_nonneg_nonneg;[discriminate|]. apply Z.mul_nonneg_nonneg;[exact mul2_nn|]. apply Z.mul_nonneg_nonneg;[exact c20_nn|exact (Z.lt_le_incl _ _ Y17)]. }
 assert (UZ:0<=1001*(muL lam2*(Yq k 17 4*lin3i04_start.N1))) by (apply Z.mul_nonneg_nonneg;[discriminate|apply Z.mul_nonneg_nonneg;[exact mul2_nn|exact YN]]).
 assert (N2Z:0<=15999*lin3i04_start.N2) by (apply Z.mul_nonneg_nonneg;[discriminate|exact n2_nn]).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok A _ A0 UZ) (baseD_ok k _ N2Z) U) as L.
 pose proof (leZ_bounds _ _ _ _ (baseU_ok k (301*lam2*2^32) ltac:(vm_compute;discriminate)) (pairD_ok A _ A0 CZ) O) as G.
 pose proof (proj2 (paid_pair a)) as Ei. rewrite EA in Ei. pose proof (proj1 (paid_pair a)) as Ep. rewrite EA in Ep.
 assert (M16:15999<=muL lam2) by (vm_compute;discriminate).
 assert (Ma:15999<=increase (S (2*a))) by (rewrite Ei;clear - M16 PP;nia).
 assert (H1:1000*increase (S (2*a))*startMassL true k<=15999*limitMass k).
 { apply (part_massL k _ 1000 15999 K P64 Y17 (lin3w08_occ.increase_n _) ltac:(discriminate) eq_refl).
   refine (Z.le_trans _ (1001*increase (S (2*a))*(Yq k 17 4*lin3i04_start.N1)) _ _ _).
   - apply Z.mul_le_mono_nonneg_r;[exact YN|clear - Ma;lia].
   - rewrite Ei. replace (1001*(paired^A*muL lam2)*(Yq k 17 4*lin3i04_start.N1)) with (paired^A*(1001*(muL lam2*(Yq k 17 4*lin3i04_start.N1)))) by ring. rewrite (Z.mul_assoc 15999). exact L. }
 pose proof (contact_underL k _ K H1) as Un.
 assert (Ov:8*4^Z.of_nat (upperP k)+3*Z.of_nat (upperP k)+12<=12*Z.of_nat (upperP k)+16+4*contactL k (S (2*a))).
 { apply (contact_overL k _ K P64 Y17). rewrite Ei. replace (150*(paired^A*muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4))) with (paired^A*(150*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))) by ring. exact G. }
 pose proof (start_positive true k ltac:(clear - K;lia)) as SP.
 assert (Sa:limitL true k (2*a)).
 { apply full_limitL. rewrite Ep. rewrite Ei in H1. revert H1 M16 PP SP. generalize (paired^A) (muL lam2) (startMassL true k) (limitMass k). clear. intros p u s l H1 M16 PP SP.
   assert (X:15999*(p*s)<=u*(p*s)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|exact M16]).
   replace (1000*(p*u)*s) with (1000*(u*(p*s))) in H1 by ring. pose proof (Z.mul_nonneg_nonneg p s ltac:(lia) ltac:(lia)). lia. }
 split;[intros Q H;exact (@prior_limit true k Q (2*a) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa)|]. split.
 - intro Li. apply full_limitL in Li. pose proof (lin3w08_occ.contact_mass k (S (2*a)) K) as E. rewrite <-E,lin3w13_rootg.cap_form,lin3w08_occ.limit_form,lin3w13_rootg.m2_form in Li.
   pose proof (lin3w22_mid.upper_big k K) as Big. change (2^20) with 1048576 in Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
   revert Li Big Dv Ov Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (contactL k (S (2*a))). clear. intros. lia.
 - split;[|clear - Un;lia]. split;[exact (contact_nn k _ K)|]. right. change (dP (lowD k 3)) with (upperP k). unfold lin3e772_index.chargeAt.
   split;[revert Ov|pose proof (Nat2Z.is_nonneg (upperP k)) as Na;pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(discriminate)) as Xn;revert Un Na Xn];generalize (4^Z.of_nat (upperP k)) (Z.of_nat (upperP k)) (contactL k (S (2*a)));clear;intros;lia.
Qed.
Theorem band_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> bandT k A=true -> bandFacts k a.
Proof.
 intros K EA T. unfold bandT in T. destruct (lin3w48_c_x40_num.occT k A) eqn:E;[|exact (high_ok k a A K EA T)].
 destruct (lin3w48_c_x40_num.occ_ok k a A K EA E) as (Li & Ov & Lw). change (15*lin3e772_index.chargeAt (upperP k) (contactL k (S (2*a)))<=112*4^Z.of_nat (upperP k)) in Lw.
 split;[exact Li|]. split;[exact Ov|]. pose proof (contact_nn k (S (2*a)) K) as N0.
 split;[exact (conj N0 (or_introl Lw))|]. unfold lin3e772_index.chargeAt in Lw. pose proof (Nat2Z.is_nonneg (upperP k)) as Na. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(discriminate)) as Xn. clear - Lw N0 Na Xn. lia.
Qed.
