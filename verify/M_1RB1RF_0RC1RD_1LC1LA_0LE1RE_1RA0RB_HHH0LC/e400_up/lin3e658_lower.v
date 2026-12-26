From L3 Require lin3e305_room lin3e316_wide lin3e318_ratio lin3e318_three lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w4 lin3e40_x lin3e41_fin lin3e437_six lin3e530_ledger lin3e550_first lin3e554_source lin3e565_tail lin3e566_law lin3e573_order lin3e596_marker lin3e597_cut lin3e597_fund lin3e597_order lin3e597_permit lin3e641_early lin3e641_seed lin3e650_second lin3e650_third lin3e656_cost lin3e658_general lin3e9_inv.
From L3 Require Import lin3e530_ledger.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e550_first lin3e573_order lin3e9_inv lin3e641_seed.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
From L3 Require Import lin3e40_x lin3e39_ncfz lin3e40_w4 lin3e41_fin lin3e316_wide lin3e318_three lin3e318_ratio lin3e305_room lin3e656_cost.
Local Open Scope nat_scope.
Local Opaque lamT kapT PL lin3e9_unit.AP lin3e15_cross.WokG mZ.
From L3 Require Import lin3e658_general lin3e641_early lin3e641_seed lin3e650_second lin3e650_third lin3e566_law lin3e596_marker lin3e597_fund lin3e597_permit lin3e597_order lin3e597_cut lin3e550_first lin3e554_source lin3e565_tail lin3e437_six.
Local Open Scope nat_scope.
Local Opaque firstPrice thirdValue initialUpper thirdLength.
Lemma age_floor a : a+7<=bound_age a.
Proof. induction a;cbn [bound_age];lia. Qed.
Theorem extend_second k x :
 7<=k -> firstPrice k x -> extendible (secondD k) (initialUpper k) x.
Proof.
 intros K X. split;[exact cz_cost|]. split;[apply middle_rapid;lia|].
 pose proof (proj1 (proj1 (second_loss k x K X))) as D.
 pose proof (early_limit k (k-7) x ltac:(lia) X) as A.
 pose proof (age_floor (S (S (S (k-7))))).
 intros j J B. refine (proj1 (proj2 (wide_properties _ D (wide_middle k _ _ _ ltac:(lia)))) _ _ B).
 unfold valueAt. rewrite scale3_here,offset3_here.
 exact (proj2 (marker_class k x j ltac:(lia) ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))
   ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
Qed.
Theorem extend_third k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 extendible (d4K k 0 0 0) (thirdValue k 0) y.
Proof.
 intros K X Y L. split;[exact cb_cost|]. split.
 - exact (conj (quick_scale 1) (conj (kap_all k 2 ltac:(lia))
     (toll_ratio (PL k 3) (regPL k 3 ltac:(lia))))).
 - pose proof (proj1 (proj1 (third_loss k x y K X Y L))) as D.
   assert (W:wide (d4K k 0 0 0)).
   { split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
     exact (conj (proj2 (clsX_D ucb3 (or_introl eq_refl))) (wokG4_K k ltac:(lia))). }
   pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as A.
   pose proof (age_floor (S (k-7))).
   pose proof (Nat.Div0.mul_div_le (y-9) 4). change (S (bound_age (S (k-7)))<=(y-9)/4) in A.
   intros j J B. refine (proj1 (proj2 (wide_properties _ D W)) _ _ B).
   change ((passAt (lamT 2) (kapT k 2) (thirdValue k 0) y j mod mZ (k+9)=c4h k)%Z).
   pose proof (Nat.Div0.mul_div_le y 2).
   rewrite (at_regular k x y j ltac:(lia) X L),(age_regular k x y j ltac:(lia) X L ltac:(lia)).
   apply fourth_regular;lia.
Qed.
