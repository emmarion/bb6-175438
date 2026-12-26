From L3 Require lin3e221_loop lin3e41_fin lin3i31_cert lin3i31_tower lin3i33_ten lin3i35_ten.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3i31_cert lin3i31_tower lin3i33_ten lin3i35_ten.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem seventeen_tower_ten : exists Wf, towerTen 13 (lin3e41_fin.d3K (level 13) 25 25 0) (dscG (level 13)) 11 10 Wf 9 4.
Proof.
 eexists. exact (tower_ten 13 25 25 0 25 ltac:(unfold level;lia) ltac:(lia) seventeen_cert lifts_seventeen).
Qed.
