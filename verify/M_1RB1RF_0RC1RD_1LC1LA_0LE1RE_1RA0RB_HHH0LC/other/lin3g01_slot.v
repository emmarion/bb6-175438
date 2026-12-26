From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e229_hit lin3e35_hcr lin3e35_kap lin3e38_sz.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma hit_window P b c x :
 RegSz P -> (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=x -> x-b<5*4^Z.of_nat P ->
 0<=hitY P b c x /\ 2*hitY P b c x<=5*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Sz B BM C CM D H.
 replace (4^Z.of_nat (2*S P+2))%Z with (256*(4^Z.of_nat P)^2)%Z.
 2:{ change 256%Z with (4^4)%Z. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (LpN_lin P). pose proof (proj1 Sz).
 unfold hitY. set (X:=(4^Z.of_nat P)%Z) in *.
 assert (I:(0<32*X-15*Z.of_nat P-26-b-4*c<128*X)%Z) by lia.
 assert (Z0:(0<=X)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ X Z0 (ltac:(lia):(x-b<=5*X-1)%Z)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ X Z0 (ltac:(lia):(0<=x-b)%Z)).
 split;nia.
Qed.
