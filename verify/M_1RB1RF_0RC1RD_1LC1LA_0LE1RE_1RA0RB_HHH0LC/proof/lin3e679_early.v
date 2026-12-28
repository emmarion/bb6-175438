From L3 Require Import d0_to_e18_cycle e15_to_e17_bval e38_to_e239_charge e39_to_w48_pow e9_to_e16_pi.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap.
Import lin3e41_fin lin3e20_zone lin3e35_kap lin3e38_lvl.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma width_small k a :
 4<=k -> 2*(k+9)<=PL k a.
Proof.
 intro K. induction a as [|a IH].
 - change (2*(k+9)<=PK k). unfold PK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
 - rewrite PL_S. unfold Pnx. lia.
Qed.
