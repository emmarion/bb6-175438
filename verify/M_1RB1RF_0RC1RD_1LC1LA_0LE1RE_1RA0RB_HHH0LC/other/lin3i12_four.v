From L3 Require lin3e305_room lin3e318_ratio lin3e318_three lin3e38_lvl lin3e41_tow lin3e584_row lin3e586_gain lin3e641_begin.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e305_room lin3e318_three.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdBase lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e35_kap.P0K.
From L3 Require Import lin3e318_ratio lin3e586_gain lin3e318_three lin3e584_row lin3e641_begin.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e35_kap.P0K lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdBase lin3e227_upper.tollL.
Local Transparent lin3e573_order.valueAt.
Local Opaque lin3e573_order.valueAt.
Lemma fourth_rapid k a : (k=a+7)%nat -> rapid (profile k 0).
Proof.
 intro Ek. destruct (fourth_credit k a Ek) as (P & Lm & C & _).
 split;[rewrite Lm;vm_compute;discriminate|]. split;[rewrite C;exact (kap_all k 3 ltac:(lia))|].
 assert (Md:dM (profile k 0)=lin3e586_gain.ceiling (dP (profile k 0))) by reflexivity.
 rewrite P in Md. unfold lin3e586_gain.ceiling in Md. rewrite Md,P.
 exact (toll_ratio _ (regPL k 4 ltac:(lia))).
Qed.
