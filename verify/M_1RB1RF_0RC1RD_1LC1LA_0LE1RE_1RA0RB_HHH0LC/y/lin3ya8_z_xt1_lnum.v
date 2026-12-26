(* lin3ya8_z_xt1_lnum: lin3xt1_lnum over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e35_kap lin3e671_law.
From L3 Require lin3e38_fin lin3e9_unit lin3e772_index lin3i04_start lin3i20_start lin3w08_occ lin3w13_rootg lin3w22_mid lin3ya0_z_w48_c_x40_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_lvl lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e547_product lin3e573_order lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt1_lnum.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq startMass limitMass startMassL root_power base_power kap2K lin3e9_unit.AP lin3i04_start.N1 lin3i04_start.N2 lin3i20_start.cL20 lin3e38_fin.M2K upperP vL lowD valueAt.
Definition highT (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& leZ (pairU a (1001*(muL lam2*(Yq k 17 4*lin3i04_start.N1)))) (baseD k (15999*lin3i04_start.N2)) &&&
 leZ (baseU k (301*lam2*2^32)) (pairD a (150*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Definition bandT (k:nat) (a:Z) : bool := if lin3ya0_z_w48_c_x40_num.occT k a then true else highT k a.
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
 intros K EA T. unfold bandT in T. destruct (lin3ya0_z_w48_c_x40_num.occT k A) eqn:E;[|exact (high_ok k a A K EA T)].
 destruct (lin3ya0_z_w48_c_x40_num.occ_ok k a A K EA E) as (Li & Ov & Lw). change (15*lin3e772_index.chargeAt (upperP k) (contactL k (S (2*a)))<=112*4^Z.of_nat (upperP k)) in Lw.
 split;[exact Li|]. split;[exact Ov|]. pose proof (contact_nn k (S (2*a)) K) as N0.
 split;[exact (conj N0 (or_introl Lw))|]. unfold lin3e772_index.chargeAt in Lw. pose proof (Nat2Z.is_nonneg (upperP k)) as Na. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(discriminate)) as Xn. clear - Lw N0 Na Xn. lia.
Qed.
End WidthS.
