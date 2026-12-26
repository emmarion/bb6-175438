From L3 Require lin3e227_upper lin3e27_geo lin3e305_room lin3e311_kappa lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_tow lin3e437_six lin3e523_paid lin3e524_update lin3e530_ledger lin3e549_normal lin3e549_second lin3e550_gain lin3e550_scale lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e595_mass.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e39_inst lin3e41_tow lin3e227_upper lin3e305_room lin3e311_kappa lin3e549_second lin3e549_normal lin3e550_gain lin3e550_scale lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque basePrice row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass lin3e83_law.pK lam3 lin3e302_pure.factor.
From L3 Require Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e437_six lin3e554_source lin3e566_law lin3e570_row lin3e595_mass.
Local Open Scope Z_scope.
Local Opaque initialUpper.
Lemma toll_bound P l a :
 RegSz P -> 2<=l -> a<=l*4^Z.of_nat P ->
 vL l a (tollL P)<=16*(l*4^Z.of_nat P).
Proof.
 intros R L A. unfold vL,tollL. rewrite (UK_R _ R).
 pose proof (L_A _ R). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 nia.
Qed.
Lemma full_test l a r P u V :
 RegSz P -> 2<=l -> a<=l*4^Z.of_nat P -> vL l a r=V ->
 16*(l*4^Z.of_nat P)<=gainAt l u (u/2)*V ->
 tollL P<=passAt l a r u (u/2).
Proof.
 intros R L A <- H.
 pose proof (Z.le_trans _ _ _ (toll_bound P l a R L A) H) as C.
 assert (E:vL l a (passAt l a r u (u/2))=gainAt l u (u/2)*vL l a r).
 { unfold passAt,inputAt,gainAt. rewrite exit_mass,scaled_mass by (pose proof (Nat.Div0.mul_div_le u 2);lia). ring. }
 rewrite <-E in C. unfold vL in C. nia.
Qed.
Lemma second_toll k u :
 (7<=k)%nat -> 16*row_scale k 1<=gainAt lam3 u (u/2)*basePrice k ->
 tollL (dP (secondD k))<=rowPrice (secondD k) (initialUpper k) u.
Proof.
 intros K H. unfold rowPrice. rewrite scale3_here,offset3_here.
 assert (E:vL lam3 (kap3K k) (initialUpper k)=basePrice k).
 { rewrite initial_mass by lia. unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity. }
 refine (full_test _ _ _ _ _ _ _ (proj1 high_scale) _ E H).
 - exact (regPL k 2 ltac:(lia)).
 - exact (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))).
Qed.
