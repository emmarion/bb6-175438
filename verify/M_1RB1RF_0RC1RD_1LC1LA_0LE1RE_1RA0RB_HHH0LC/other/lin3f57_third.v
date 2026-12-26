From L3 Require lin3e305_room lin3e318_ratio lin3e318_three lin3e38_lvl lin3e39_inst lin3e41_fin.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e38_lvl lin3e39_inst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e318_three lin3e41_fin.
Local Open Scope Z_scope.
Local Opaque lin3e93_sweep.p4.
From L3 Require Import lin3e318_three lin3e39_inst lin3e41_fin lin3e305_room lin3e318_ratio.
Local Open Scope Z_scope.
Lemma third_rapid k : (3<=k)%nat -> rapid (d4K k 0 0 0).
Proof.
 intro H. split;[change (16<=lamT 2);vm_compute;discriminate|].
 exact (conj (kap_all k 2 H) (toll_ratio _ (regPL k 3 H))).
Qed.
Lemma third_divides : (4|lamT 2).
Proof. exists (lamT 2/4). vm_compute. reflexivity. Qed.
