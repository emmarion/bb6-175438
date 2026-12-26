From L3 Require lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_fin.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e41_fin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT PL lin3e9_unit.AP lin3e15_cross.WokG lin3e9_inv.mZ.
From L3 Require Import lin3e41_fin lin3e20_zone lin3e35_kap lin3e38_lvl.
Local Open Scope nat_scope.
Local Transparent PL.
Lemma width_small k a :
 7<=k -> 2*(k+9)<=PL k a.
Proof.
 intro K. induction a as [|a IH].
 - change (2*(k+9)<=PK k). unfold PK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
 - rewrite PL_S. unfold Pnx. lia.
Qed.
