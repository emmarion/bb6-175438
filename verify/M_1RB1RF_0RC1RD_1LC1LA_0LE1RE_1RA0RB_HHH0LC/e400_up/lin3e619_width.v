From L3 Require lin3e20_zone lin3e216_room lin3e35_kap lin3e38_lvl lin3e514_deficit lin3e565_seed lin3e584_plan lin3e596_reserve lin3e597_height lin3e605_dispatch lin3e605_split lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e565_seed lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap.
From L3 Require Import lin3e35_kap lin3e38_lvl lin3e216_room lin3e514_deficit lin3e565_seed lin3e584_plan lin3e596_reserve lin3e597_height lin3e605_dispatch lin3e605_split.
Local Open Scope nat_scope.
Local Opaque altitude lin3e573_guard.nextHeight contactHeight P0K.
Theorem headroom k :
 altitude k 1+3*P0K k=2*PL k 5+2.
Proof.
 change (altitude k 1+3*P0K k=2*Pnx (Pnx (thirdSize k))+2).
 destruct (first_cost k) as [A B]. destruct (reserve_prices k) as [C D].
 pose proof (exponent_distance k) as E.
 unfold PEof,thirdSize,Pnx in *. lia.
Qed.
Local Transparent P0K.
Lemma fits_next k bare q gd :
 inRange k bare q gd ->
 q+altitude k 1+16<=Pnx (PL k 5).
Proof.
 intros (_ & _ & _ & _ & A). pose proof (headroom k).
 assert (L:4<=P0K k) by (unfold P0K;lia).
 unfold Pnx. unfold farSize in A. destruct bare;lia.
Qed.
Theorem price_ceiling k bare q gd v :
 inRange k bare q gd ->
 (Z.of_nat v<=p4 (q+altitude k 1+16))%Z ->
 (Z.of_nat v<=p4 (Pnx (PL k 5)))%Z.
Proof. intros G H. exact (Z.le_trans _ _ _ H (compare_p4 _ _ (fits_next _ _ _ _ G))). Qed.
