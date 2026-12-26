From L3 Require lin3e41_tow lin3e550_first lin3e568_cut lin3e570_row lin3e573_land lin3e581_paid lin3e584_plan lin3e584_row lin3e587_inside lin3e588_cost lin3e588_part lin3e591_adjust lin3e591_tests lin3e9_inv.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e570_row lin3e573_land lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e581_paid lin3e587_inside lin3e588_cost lin3e588_part.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL mZ lin3e35_kap.P0K.
From L3 Require Import lin3e591_adjust lin3e581_paid lin3e591_tests.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma one_child k x y z u :
 let d:=profile k z in let r:=amount k z in
 60<=k -> firstPrice k x -> firstThird k x y -> z<=k -> ready k z ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) -> childCert k z u ->
 accepts (dP d) (hitAt d r u).
Proof.
 intros d r K X Y Z0 [C [_ L]] F (a & h & t & [H W] & G).
 pose proof (plain_hit k x y z u h K X Y H W Z0 L
    (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia))) as E.
 pose proof (proj1 (row_hit d r u (proj2 (profile_ok k z K Z0)) (proj1 C) F)) as B.
 exists a,h,t. rewrite <-E in G. fold d r in G.
 assert (Q:Z.to_N (hitAt d r u mod mZ h)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
Theorem cert_part k x y I z n :
 60<=k -> firstPrice k x -> firstThird k x y -> ready k z -> billFor k I z n ->
 localCert k z n -> earlyPart k z n.
Proof.
 intros K X Y A B E.
 pose proof (cert_left k x y I z n K X Y A B E) as T.
 split;[exact T|intros l L U].
 apply (one_child k x y z _ K X Y (proj1 B) A);[|exact (proj2 E l L U)].
 intros u J.
 destruct A as [C [V R]]. destruct B as [Z0 [_ Q]].
 destruct (profile_ok k z K Z0) as [D S0].
 pose proof (proj1 (cost_exact k z n K Z0 R) Q) as W.
 apply (fund_inside _ _ (n-1) u D S0 (proj1 C) W ltac:(lia)).
 apply (proj2 (early_inside k z (n-1) u K Z0 V (proj1 C) W ltac:(lia))).
 exact (T u ltac:(lia)).
Qed.
