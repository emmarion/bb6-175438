From L3 Require lin3e229_hit lin3e35_hcr lin3e35_kap lin3e38_sz lin3e767_shift.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e38_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.AP lin3e9_unit.KR.
From L3 Require Import lin3e229_hit lin3e767_shift.
Local Open Scope Z_scope.
Theorem shift_room P b c x :
 RegSz P -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 shiftedPrice P x ->
 0<=hitY P b c x /\
 8*hitY P b c x+8<=23*4^Z.of_nat (2*S P+2).
Proof.
 intros Sz B BM C CM [L H].
 replace (4^Z.of_nat (2*S P+2)) with (256*(4^Z.of_nat P)^2).
 2:{ change 256 with (4^4). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (LpN_lin P). pose proof (proj1 Sz).
 unfold hitY. set (X:=4^Z.of_nat P) in *.
 assert (I:0<32*X-15*Z.of_nat P-26-b-4*c<128*X) by lia.
 assert (Z0:0<=X) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ X Z0 (ltac:(lia):4*(x-b)<=22*X-16)).
 split;nia.
Qed.
