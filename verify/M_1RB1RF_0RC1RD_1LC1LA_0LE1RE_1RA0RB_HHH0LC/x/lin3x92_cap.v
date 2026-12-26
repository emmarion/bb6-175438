From L3 Require lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e309_factors lin3e38_k2 lin3e38_sz lin3e41_tow lin3e504_hist lin3e555_order lin3e573_order lin3e653_find lin3e659_bound lin3e669_origin lin3e699_guard lin3e699_pin lin3e83_law lin3e93_sweep lin3e9_unit lin3i04_start lin3i20_start lin3w13_rootg lin3w22_mid lin3w24_rootg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e659_bound lin3e653_find lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e699_guard lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i04_start lin3i20_start lin3e309_factors lin3w13_rootg lin3e653_find lin3e659_bound.
Local Open Scope Z_scope.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass root_power base_power kap2K pK AP N1 N2 cL20 lin3e38_fin.M2K due upperP vL capital lowD tollL.
Lemma marker_gone d r u : AP (dP d)<valueAt d r u 0 -> wideMarker d r u=0%nat.
Proof.
 intro H. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (_ & _ & G). fold (wideMarker d r u) in G.
 destruct (Nat.eq_dec (wideMarker d r u) 0);[assumption|].
 specialize (G 0%nat ltac:(lia)). apply Z.leb_le in G. lia.
Qed.
Theorem toll_zero k : (7<=k)%nat -> 64<=pK k ->
 lam2*lam2*2^37*2^pK k<=3*cL20*4096*lin3e699_pin.measured k (lastTurn k) ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0.
Proof.
 intros K P H. apply (lin3w24_rootg.over_toll k (S (lastTurn k)) 0 K P ltac:(lia)).
 unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 unfold lin3e699_pin.measured in H. rewrite bp_form.
 set (q:=lastTurn k) in *. clearbody q.
 assert (L0:0<lam2) by (vm_compute;reflexivity).
 assert (E:lam2^Z.of_nat (q+2)=lam2*lam2^Z.of_nat (S q)).
 { replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) by lia. apply Z.pow_succ_r. lia. }
 rewrite E in H. apply (Z.mul_le_mono_pos_l _ _ lam2 L0).
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ H (Z.eq_le_incl _ _ _)));ring.
Qed.
Theorem marker_zero k : (7<=k)%nat ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0 ->
 wideMarker (lowD k 3) (due k 0%nat) (S (lastTurn k))=0%nat.
Proof.
 intros K T. destruct (bottom_ready k K) as [_ R]. destruct R as (_ & _ & _ & _ & A & _).
 apply marker_gone. rewrite dp_row in A|-*. lia.
Qed.
Definition fee_ok (e:Z) : bool := (lam2+256)*lin3i04_start.N1<=?256*(lin3i04_start.N2*(e*(1021*256*1021)*lam2))*lam2.
Lemma fee_const : fee_ok 9=true. Proof. vm_compute. reflexivity. Qed.
Lemma fee_alg l y n1 n2 e g b : 0<l -> 0<=y -> 0<=n1 -> 0<=n2 -> 0<=e -> l<=g -> (l+256)*n1<=256*(n2*(e*l))*l -> e*(l*g*y)<=b -> (g+256)*y*n1<=256*(n2*b).
Proof.
 intros L Y A B E G H T.
 assert (S1:256*n1*l<=256*n1*g) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S2:l*((g+256)*n1)<=g*((l+256)*n1)) by lia.
 assert (S3:g*((l+256)*n1)<=g*(256*(n2*(e*l))*l)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S4:(g+256)*n1<=256*(n2*(e*l))*g).
 { apply (Z.mul_le_mono_pos_l _ _ l L). refine (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 _)). apply Z.eq_le_incl. ring. }
 refine (Z.le_trans _ (256*(n2*(e*(l*g*y))) ) _ _ _).
 - replace ((g+256)*y*n1) with (y*((g+256)*n1)) by ring. replace (256*(n2*(e*(l*g*y)))) with (y*(256*(n2*(e*l))*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;assumption.
 - apply Z.mul_le_mono_nonneg_l;[discriminate|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Local Transparent tollL.
Theorem fee_cap k : (7<=k)%nat -> 64<=pK k -> 9*(1021*256*1021*lin3e699_pin.measured k (lastTurn k))<=2^pK k ->
 valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K P B.
 assert (H:(1*gainAt lam2 (S (lastTurn k)) 0+256)*Yq k 20 5*N1<=256*(N2*base_power k)).
 { rewrite bp_form,Z.mul_1_l.
   unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   set (q:=lastTurn k) in *. clearbody q.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   assert (Yp:0<Yq k 20 5) by exact (yq_pos k K).
   assert (G:lam2<=lam2^Z.of_nat (S q)).
   { rewrite <-(Z.pow_1_r lam2) at 1. apply Z.pow_le_mono_r;[exact L0|lia]. }
   assert (E:lam2^Z.of_nat (q+2)=lam2*lam2^Z.of_nat (S q)).
   { replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) by lia. apply Z.pow_succ_r. lia. }
   unfold lin3e699_pin.measured in B. rewrite E in B.
   apply (fee_alg lam2 (Yq k 20 5) N1 N2 (9*(1021*256*1021)) _ _ L0 (Z.lt_le_incl _ _ Yp) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(discriminate) G).
   - apply Z.leb_le. exact fee_const.
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) B). ring. }
 pose proof (lin3w22_mid.part_mass k _ 1 256 K P (lin3w22_mid.gain_nn _ _) ltac:(lia) ltac:(lia) H) as M. rewrite Z.mul_1_l in M.
 destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (mass_mark (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0 D ltac:(lia)) as E. rewrite cap_row,mass_row,lam_row in E.
 rewrite <-E in M. clear E H.
 pose proof (kap_tiny k K) as A. rewrite limit_form in A,M. pose proof (kap_nn k K) as Kn.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 pose proof (reg_row k K) as Rg.
 assert (Tl:3*tollL (upperP k)=32*4^Z.of_nat (upperP k)-9*Z.of_nat (upperP k)-20).
 { unfold tollL. rewrite (lin3e38_sz.UK_R _ Rg). pose proof (lin3e38_sz.L_A _ Rg) as LA. lia. }
 rewrite p4_eq.
 revert A Kn M Dv Big Na Tl. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0) (tollL (upperP k)). clear. intros. lia.
Qed.
