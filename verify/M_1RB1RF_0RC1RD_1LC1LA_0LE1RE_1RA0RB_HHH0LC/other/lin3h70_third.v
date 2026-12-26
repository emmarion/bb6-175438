From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e302_pure lin3e304_many lin3h15_base lin3h68_root lin3e514_deficit lin3e566_weight lin3e566_law lin3e598_upper lin3h68_price.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition thirdBaseL (b:Line) k := childWeight (upstairs k) lam3 (basePriceL b k).
Lemma third_scaleL b k : (6<=k)%nat -> thirdBase k=seedFactor b*thirdBaseL b k.
Proof.
 intro K. unfold thirdBase,thirdBaseL,childWeight. rewrite (base_scale b k K).
 generalize (factor (upstairs k) lam3) (muL lam3) (lam3^3) (seedFactor b) (basePriceL b k). intros. ring.
Qed.
Lemma third_positiveL b k : (7<=k)%nat -> 0<thirdBaseL b k.
Proof.
 intro K. pose proof (third_positive k K) as P. rewrite (third_scaleL b k ltac:(lia)) in P.
 pose proof (factor_range b). nia.
Qed.
Local Opaque Z.pow.
Local Transparent Z.pow.
Lemma third_threshold ka :
 threshold ka 2=vL (lamT 2) (kapT ka 2) ((4^Z.of_nat (PL ka 3)-(12*Z.of_nat (PL ka 3)+16))/4+1).
Proof. reflexivity. Qed.
