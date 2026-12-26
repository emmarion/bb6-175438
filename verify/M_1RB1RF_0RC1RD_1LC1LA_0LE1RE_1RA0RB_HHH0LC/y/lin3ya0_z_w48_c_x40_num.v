(* lin3ya0_z_w48_c_x40_num: lin3w48_c_x40_num, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e223_place lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e573_order lin3e697_power lin3e772_index lin3e83_law lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h68_root lin3i04_start lin3i20_start lin3w08_occ lin3w08_root lin3w08_start lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e573_order lin3e697_power lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_x40_num.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass.
Definition occT (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& leZ (pairU a (lam2*(Yq k 17 4*lin3i04_start.N1))) (baseD k lin3i04_start.N2) &&&
 leZ (baseU k (68317413375*2^70+1)) (pairD a ((2^40-1)*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Theorem occ_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> occT k A=true ->
 (forall Q,(Q<S (2*a))%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (S (2*a)) /\
 15*lin3e772_index.chargeAt (upperP k) (lin3e573_order.valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) (S (2*a)) (lin3e259_index.markerAt 2 (S (2*a))))<=112*4^Z.of_nat (upperP k).
Proof.
 intros K EA T. unfold occT in T. repeat rewrite lazy_and in T. destruct T as (((Se & A1) & U) & O). apply Z.leb_le in A1.
 destruct (seed_ok k Se) as (P64 & Y17 & _). assert (A0:0<=A) by (clear - A1;lia). assert (K6:(6<=k)%nat) by (clear - K;lia).
 assert (L0:0<=lam2) by (vm_compute;discriminate). assert (PP:0<=paired^A) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y17)|exact n1_nn]).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok A _ A0 (Z.mul_nonneg_nonneg _ _ L0 YN)) (baseD_ok k _ n2_nn) U) as L.
 assert (CY:0<=lin3i20_start.cL20*4096*Yq k 17 4) by (apply Z.mul_nonneg_nonneg;[exact c20_nn|exact (Z.lt_le_incl _ _ Y17)]).
 assert (CZ:0<=(2^40-1)*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4))) by (apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|apply Z.mul_nonneg_nonneg;[exact mul2_nn|exact CY]]).
 pose proof (leZ_bounds _ _ _ _ (baseU_ok k (68317413375*2^70+1) ltac:(vm_compute;discriminate)) (pairD_ok A _ A0 CZ) O) as G.
 assert (Sa:limitL true k (2*a)).
 { apply lin3w08_root.line_sharp;[exact K|exact P64|exact Y17|]. rewrite (proj1 (paid_pair a)),EA.
   refine (Z.le_trans _ _ _ _ L). rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[exact PP|].
   assert (L1:1<=lam2) by (vm_compute;discriminate). revert YN L1. generalize (Yq k 17 4*lin3i04_start.N1) lam2. clear. intros. nia. }
 assert (Lim:forall Q,(Q<S (2*a))%nat -> limitL true k Q) by (intros Q H;exact (@prior_limit true k Q (2*a) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa)).
 split;[exact Lim|]. split.
 - apply lin3w08_occ.sharp_over;[exact K|exact P64|apply Lim;clear - A1 EA;lia|]. rewrite (proj2 (paid_pair a)),EA.
   pose proof (Z.pow_pos_nonneg 2 (scaleZ k) eq_refl (scale_nn k)) as P. rewrite <-base_form in P. revert G P.
   generalize (base_power k) (paired^A) (muL lam2) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p u c G P.
   replace ((2^40-1)*(p*u*c)) with (p*((2^40-1)*(u*c))) by (generalize (2^40-1);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ G). clear - P. lia.
 - refine (proj1 (proj2 (proj2 (lin3w08_occ.occupied_class k a K _)))).
   rewrite (lin3w08_root.line_start k K6). apply lin3w08_start.sharp_seed;[exact K6|exact P64| |exact Y17|].
   + rewrite EA. exact (Z.mul_nonneg_nonneg _ _ PP L0).
   + rewrite EA. refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) L). rewrite <-!Z.mul_assoc. reflexivity.
Qed.
End WidthS.
