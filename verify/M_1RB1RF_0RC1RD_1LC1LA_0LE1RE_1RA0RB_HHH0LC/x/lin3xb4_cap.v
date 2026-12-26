From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e309_factors lin3e35_kap lin3e38_k2 lin3e38_sz lin3e39_inst lin3e41_tow lin3e547_product lin3e555_order lin3e573_order lin3e659_bound lin3e669_origin lin3e699_pin lin3e725_tag lin3e735_plain lin3e83_law lin3e93_sweep lin3h15_e504_hist lin3h68_root lin3h70_root lin3h98_mass lin3i04_start lin3i20_start lin3w13_rootg lin3w22_mid lin3x91_odd lin3x92_cap.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e659_bound lin3e20_zone lin3e699_pin lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e39_inst lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i04_start lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg lin3e659_bound.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK lin3e9_unit.AP N1 N2 cL20 lin3e38_fin.M2K lin3e504_hist.due upperP vL capital lowD tollL.
Local Notation dueL k := (@lin3h15_e504_hist.due true k 0%nat).
Lemma plain_rootL k : (7<=k)%nat -> lin3e725_tag.plainRow (lowD k 3) (dueL k).
Proof.
 intro K. destruct (lin3h70_root.bottom_readyL true k K) as [V A].
 split;[exact V|]. split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2)%nat. unfold Pnx. lia.
 - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
   exact (lin3e735_plain.tier_residue k 0 K x).
Qed.
Theorem toll_zeroL k (Q:nat) : (7<=k)%nat -> 64<=pK k ->
 lam2*lam2*2^37*16336*2^pK k<=3*cL20*4096*lin3e699_pin.measured k Q ->
 tollL (upperP k)<=valueAt (lowD k 3) (dueL k) (S Q) 0.
Proof.
 intros K P H.
 assert (G0:0<=gainAt lam2 (S Q) 0).
 { unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l. apply Z.pow_nonneg. vm_compute. discriminate. }
 pose proof (lin3x91_odd.mark_toll_sharp k (S Q) 0 K P (Nat.le_0_l _) G0) as T. rewrite dp_row in T. apply T. clear T.
 unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 unfold lin3e699_pin.measured in H. rewrite bp_form.
 assert (L0:0<lam2) by (vm_compute;reflexivity).
 assert (E:lam2^Z.of_nat (Q+2)=lam2*lam2^Z.of_nat (S Q)).
 { replace (Z.of_nat (Q+2)) with (Z.succ (Z.of_nat (S Q))) by lia. apply Z.pow_succ_r. lia. }
 rewrite E in H. apply (Z.mul_le_mono_pos_l _ _ lam2 L0).
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ H (Z.eq_le_incl _ _ _)));ring.
Qed.
Theorem marker_zeroL k (Q:nat) : (7<=k)%nat ->
 tollL (upperP k)<=valueAt (lowD k 3) (dueL k) (S Q) 0 -> wideMarker (lowD k 3) (dueL k) (S Q)=0%nat.
Proof.
 intros K T. destruct (bottom_ready k K) as [_ R]. destruct R as (_ & _ & _ & _ & A & _).
 apply lin3x92_cap.marker_gone. rewrite dp_row in A|-*. lia.
Qed.
Definition fee_okL (e:Z) : bool := (lam2+256*16336)*lin3i04_start.N1<=?(256*16336)*(lin3i04_start.N2*(e*lam2))*lam2.
Lemma fee_constL : fee_okL 40960=true. Proof. vm_compute. reflexivity. Qed.
Lemma fee_algc c l y n1 n2 e g b : 0<c -> 0<l -> 0<=y -> 0<=n1 -> 0<=n2 -> 0<=e -> l<=g -> (l+c)*n1<=c*(n2*(e*l))*l -> e*(l*g*y)<=b -> (g+c)*y*n1<=c*(n2*b).
Proof.
 intros C L Y A B E G H T.
 assert (S1:c*n1*l<=c*n1*g) by (apply Z.mul_le_mono_nonneg_l;nia).
 assert (S2:l*((g+c)*n1)<=g*((l+c)*n1)) by nia.
 assert (S3:g*((l+c)*n1)<=g*(c*(n2*(e*l))*l)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S4:(g+c)*n1<=c*(n2*(e*l))*g).
 { apply (Z.mul_le_mono_pos_l _ _ l L). refine (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 _)). apply Z.eq_le_incl. ring. }
 refine (Z.le_trans _ (c*(n2*(e*(l*g*y))) ) _ _ _).
 - replace ((g+c)*y*n1) with (y*((g+c)*n1)) by ring. replace (c*(n2*(e*(l*g*y)))) with (y*(c*(n2*(e*l))*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;assumption.
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Local Transparent tollL vL.
Theorem fee_capL k (Q:nat) : (7<=k)%nat -> 64<=pK k -> 40960*lin3e699_pin.measured k Q<=2^pK k ->
 valueAt (lowD k 3) (dueL k) (S Q) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K P B.
 assert (H:(1*gainAt lam2 (S Q) 0+256*16336)*Yq k 20 5*N1<=(256*16336)*(N2*base_power k)).
 { rewrite bp_form,Z.mul_1_l.
   unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   assert (Yp:0<Yq k 20 5) by exact (yq_pos k K).
   assert (G:lam2<=lam2^Z.of_nat (S Q)).
   { rewrite <-(Z.pow_1_r lam2) at 1. apply Z.pow_le_mono_r;[exact L0|lia]. }
   assert (E:lam2^Z.of_nat (Q+2)=lam2*lam2^Z.of_nat (S Q)).
   { replace (Z.of_nat (Q+2)) with (Z.succ (Z.of_nat (S Q))) by lia. apply Z.pow_succ_r. lia. }
   unfold lin3e699_pin.measured in B. rewrite E in B.
   apply (fee_algc (256*16336) lam2 (Yq k 20 5) N1 N2 40960 _ _ ltac:(lia) L0 (Z.lt_le_incl _ _ Yp) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(discriminate) G).
   - apply Z.leb_le. exact fee_constL.
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) B). ring. }
 pose proof (lin3w22_mid.part_mass k _ 1 (256*16336) K P (lin3w22_mid.gain_nn _ _) ltac:(lia) ltac:(lia) H) as M. rewrite Z.mul_1_l in M.
 pose proof (lin3h68_root.mass_scale true k ltac:(lia)) as ES. unfold lin3h68_root.seedFactor in ES. rewrite ES in M.
 assert (M2:gainAt lam2 (S Q) 0*lin3h68_root.startMassL true k<=256*limitMass k) by nia. clear M ES H.
 pose proof (lin3h98_mass.root_mass true k (S Q) 0 K (Nat.le_0_l _)) as E. rewrite <-E in M2. clear E.
 rename M2 into M. unfold lin3e27_geo.vL,lin3e27_geo.lam2 in M.
 pose proof (kap_tiny k K) as A. rewrite limit_form in A,M. pose proof (kap_nn k K) as Kn.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 pose proof (reg_row k K) as Rg.
 assert (Tl:3*tollL (upperP k)=32*4^Z.of_nat (upperP k)-9*Z.of_nat (upperP k)-20).
 { unfold tollL. rewrite (lin3e38_sz.UK_R _ Rg). pose proof (lin3e38_sz.L_A _ Rg) as LA. lia. }
 rewrite p4_eq.
 revert A Kn M Dv Big Na Tl. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (dueL k) (S Q) 0) (tollL (upperP k)). clear. intros. lia.
Qed.
