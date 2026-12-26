From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin lin3e227_upper lin3e550_first lin3e566_law lin3e570_row lin3e653_start lin3e597_mass lin3e565_tail lin3e768_choose lin3e565_seed.
Local Open Scope Z_scope.
Local Opaque lamT kapT thirdBase horizonX tollL.
Lemma third_start k : (7<=k)%nat ->
 vL (lamT 2) (kapT k 2) (thirdValue k 0)=thirdBase k.
Proof.
 intro K. pose proof (computed_second k K) as X.
 pose proof (proj1 (proj2 (second_before_root k _ ltac:(lia) X))) as B.
 pose proof (third_tail (horizonX k) ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:(0<thirdLength (horizonX k))%nat) by lia.
 rewrite <-(formula_regular k _ 0 ltac:(lia) X J),(mass_regular k _ 0 ltac:(lia) X J).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma extra_off k :
 tollL (PL k 3)<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k) -> extra k=false.
Proof.
 intro H. unfold extra,missing. cbv zeta. change (dP (d4K k 0 0 0)) with (PL k 3).
 rewrite (proj2 (Z.ltb_ge _ _) H). apply Bool.andb_false_r.
Qed.
