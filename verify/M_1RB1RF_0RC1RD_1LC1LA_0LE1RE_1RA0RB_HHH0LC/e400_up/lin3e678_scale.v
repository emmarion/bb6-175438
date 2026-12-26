From L3 Require lin3e15_cross lin3e15_ucls lin3e35_hcr lin3e678_range.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e15_ucls lin3e15_cross.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e108_end.UKg lin3e9_unit.AP lin3b1_jump.LpN.
From L3 Require Import lin3e35_hcr lin3e678_range.
Local Open Scope nat_scope.
Local Opaque startBand endBand.
Local Open Scope nat_scope.
Local Transparent startBand.
Definition scaleInput cl D := (3*(D+Z.of_N (ub cl)+uD cl)-16)%Z.
Definition dropScale cl D := Z.to_nat ((Z.log2 (scaleInput cl D)-3)/2).
Lemma band_power cl K D :
 let g:=scaleInput cl D in
 ((startBand cl K<=D)%Z <-> (2^(2*Z.of_nat K+3)<=g)%Z).
Proof.
 intros g. unfold g,scaleInput,startBand.
 replace (2*Z.of_nat K+3)%Z with (2*Z.of_nat (S K)+1)%Z by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2)%Z with 4%Z.
 rewrite pow4_L. change (2^1)%Z with 2%Z. lia.
Qed.
Lemma scale_at cl D K :
 (startBand cl K<=D<startBand cl (S K))%Z -> dropScale cl D=K.
Proof.
 intro L. set (g:=scaleInput cl D).
 assert (A:(2^(2*Z.of_nat K+3)<=g)%Z) by exact (proj1 (band_power cl K D) (proj1 L)).
 assert (B:(g<2^(2*Z.of_nat (S K)+3))%Z).
 { destruct (Z_lt_ge_dec g (2^(2*Z.of_nat (S K)+3))) as [Y|Y];[exact Y|].
   pose proof (proj2 (band_power cl (S K) D) (Z.ge_le _ _ Y)). lia. }
 assert (G:(0<g)%Z) by (pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat K+3) ltac:(lia) ltac:(lia));lia).
 apply Z.log2_le_pow2 in A;[|exact G]. apply Z.log2_lt_pow2 in B;[|exact G].
 unfold dropScale. fold g. lia.
Qed.
