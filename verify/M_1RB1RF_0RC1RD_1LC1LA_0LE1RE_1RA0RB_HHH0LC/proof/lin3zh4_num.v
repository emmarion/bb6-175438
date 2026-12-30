From L3 Require Import c5_to_xv5_slot e20_to_xh4_ser e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e495_to_e498_short e726_to_xu2_inst
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read.
(* The first two roots pay immediately at their stopping dates. *)
From Coq Require Import Arith Bool Lia List ZArith NArith.
From L3 Require lin3e27_geo lin3e35_kap lin3i04_start lin3i20_start.
Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured
 lin3e259_index lin3e309_factors lin3e547_product lin3e555_order lin3h68_root lin3i04_start
 lin3i20_start lin3w13_rootg.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Local Opaque root_power startMass limitMass pK Yq N1 N2.
(* After cancelling the common scale, check the two markers we
   actually use. The preceding root visit is below the ceiling.
   At date C even marker floor(C/2) pays the toll. *)
Definition root_test b k C :=
 let z:=seedFactor b in
 (lam2*(z*16*2^32)*base_power k<=?gainAt lam2 C (C/2)*(cL20*4096*Yq k 20 5)) &&
 (increase (C-1)*Yq k 20 5*N1<=?z*(N2*base_power k)).
Theorem first_by_price b k C :
 (4<=k)%nat -> root_test b k C=true -> firstOverL b k C /\ rootFirstL b k C.
Proof.
 intros K T. unfold root_test in T. rewrite Bool.andb_true_iff,!Z.leb_le in T.
 destruct T as (L & H). set (G:=gainAt lam2 C (C/2)).
 pose proof (factor_range b) as F. pose proof (start_positive b k K) as S.
 pose proof (sharp_limit k _ (seedFactor b) K (proj1 (increase_step (C-1))) ltac:(lia) H) as Early.
 pose proof (mass_above k G (seedFactor b*16) K
    (lin3w11_rows.gain_nn lam2 C (C/2) ltac:(unfold lam2;lia)) L) as Late.
 rewrite (mass_scale b k K) in Early,Late.
 assert (Pay:16*(lam2*root_power k)<=G*startMassL b k).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ (seedFactor b) ltac:(lia))). nia. }
 destruct (root_bounds k K) as [N A _ Toll _ _].
 split.
 - split.
   + intros i I. refine (@lin3h17_e546_cut.prior_limit b k i (C-1) K ltac:(lia) _).
     apply full_limitL. nia.
   + intro H0. apply (proj1 (full_limitL _ _ _)) in H0.
     assert (R:G<=increase C).
     { change (G<=gainAt lam2 C (markerAt 2 C)).
       apply gain_order;[unfold lam2;lia|lia|].
       change (C/2<=(C+1)/2)%nat. apply Nat.Div0.div_le_mono;lia. }
     pose proof (proj1 (lin3e547_unit.initial_ratio k K)). unfold lam2 in *. nia.
 - left. cbv zeta. change (lin3e41_tow.dP (lowD k 3)) with (upperP k).
   apply (proj2 (lin3e586_gain.price_order lam2 (kap2K k) _ _ ltac:(unfold lam2;lia))).
   pose proof (lin3exv_rows.root_mass_at b k C (C/2)%nat K (lin3w11_rows.half_le C)) as Mass.
   refine (Z.le_trans _ (G*startMassL b k) _ _ (Z.eq_le_incl _ _ (eq_sym Mass))).
   rewrite <-Z.mul_assoc in Toll. lia.
Qed.
