From L3 Require lin3e227_upper lin3e27_geo lin3e305_room lin3e305_transfer lin3e309_factors lin3e311_kappa lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_tow lin3e437_six lin3e523_paid lin3e524_update lin3e530_ledger lin3e549_curve lin3e549_normal lin3e549_second lin3e550_gain lin3e550_scale lin3e554_source lin3e555_order lin3e566_law lin3e573_order lin3e595_mass lin3e698_rate lin3e698_scale lin3e698_toll lin3e726_cap lin3e83_law lin3e9_unit.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e39_inst lin3e41_tow lin3e83_law lin3e227_upper lin3e305_room lin3e305_transfer lin3e309_factors lin3e311_kappa lin3e549_second lin3e549_normal lin3e549_curve lin3e550_gain lin3e550_scale lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque basePrice row_scale base_power root_power lin3e547_product.startMass pK lam3 lin3e302_pure.factor.
From L3 Require Import lin3e437_six lin3e554_source lin3e566_law lin3e698_toll.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX accepts initialUpper.
From L3 Require Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e595_mass lin3e698_rate lin3e698_scale lin3e573_order lin3e9_unit lin3e726_cap.
Local Open Scope Z_scope.
Local Opaque lin3e668_law.finalCall.
Local Transparent pK base_power.
Lemma rate_at k u j x :
 (7<=k)%nat -> 0<=x -> 4+pK k<=x+(568+2*Z.of_nat k) ->
 2^x<=gainAt lam3 u j ->
 16*row_scale k 1<=gainAt lam3 u j*basePrice k.
Proof.
 intros K X H G.
 pose proof (proj1 (second_band k ltac:(lia))) as B. unfold base_power in B.
 exact (above_rate _ _ (pK k) (568+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (base_positive k ltac:(lia)))
   (Z.lt_le_incl _ _ (scale_pos k 1)) ltac:(unfold pK;lia) ltac:(lia) X B G H).
Qed.
Lemma toll_at l a r P u j V :
 (j<=u)%nat -> RegSz P -> 2<=l -> a<=l*4^Z.of_nat P -> vL l a r=V ->
 16*(l*4^Z.of_nat P)<=gainAt l u j*V ->
 tollL P<=passAt l a r u j.
Proof.
 intros J R L A <- H.
 pose proof (Z.le_trans _ _ _ (toll_bound P l a R L A) H) as C.
 assert (E:vL l a (passAt l a r u j)=gainAt l u j*vL l a r).
 { unfold passAt,inputAt,gainAt. rewrite exit_mass,scaled_mass by (lia). ring. }
 rewrite <-E in C. unfold vL in C. nia.
Qed.
Lemma price_high k u j x :
 (7<=k)%nat -> (j<=u)%nat -> 0<=x -> 4+pK k<=x+(568+2*Z.of_nat k) ->
 2^x<=gainAt lam3 u j ->
 AP (dP (secondD k))<valueAt (secondD k) (initialUpper k) u j.
Proof.
 intros K J X B G. pose proof (rate_at k u j x K X B G) as H.
 refine (Z.lt_le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (second_ready k K))))))) _).
 unfold valueAt. rewrite scale3_here,offset3_here.
 assert (E:vL lam3 (kap3K k) (initialUpper k)=basePrice k).
 { rewrite initial_mass by lia. unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity. }
 refine (toll_at _ _ _ _ _ _ _ J _ (proj1 high_scale) _ E H).
 - exact (regPL k 2 ltac:(lia)).
 - exact (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))).
Qed.
