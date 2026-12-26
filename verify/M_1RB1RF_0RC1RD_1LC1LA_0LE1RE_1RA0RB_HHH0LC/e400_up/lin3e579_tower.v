From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e579_age lin3e267_class lin3e267_law lin3e35_kap lin3e579_speed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque kapT lamT cT.
Lemma generated_class k i cl h a b w :
 3<=k -> 2*S h<=PbK k -> compatible (descriptor k i cl h a b w).
Proof.
 intros K H.
 unfold compatible,capital,vL. cbv beta iota zeta delta [descriptor dlam dkap dh dc residue].
 split;[exact (scale_even _)|].
 split;[apply Z.mod_pos_bound,mZ_pos|].
 rewrite Z.add_comm. exact (res_modc _ _ _ _ (mZ_pos _) (res_tower k h (S i) K H)).
Qed.
Theorem generated_alignment k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S h<=PbK k -> LvD d ->
 S h<=speed (S i)*(u-u/2) -> alignedScan d r u.
Proof.
 intros d K H D A. apply (proj2 (youngest d r u D (generated_class k i cl h a b w K H))).
 exact (scale_age (S i) (u-u/2) h (capital d r) A).
Qed.
