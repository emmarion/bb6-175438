From L3 Require lin3e27_geo lin3h22_values lin3h30_ladder.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e27_geo lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Lemma lam2_deep : (4^64 | lam2^8).
Proof. exists (1042441^8). reflexivity. Qed.
Lemma coef_deep u k : (k+3<=u)%nat -> (lam2^8 | coefAt u k).
Proof.
 intro H. unfold coefAt,wt. apply Z.divide_mul_r. apply Z.divide_mul_r.
 exists (lam2^Z.of_nat (2*(u-k)+2-8)). rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
