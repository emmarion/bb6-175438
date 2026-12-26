From L3 Require lin3e550_first lin3e573_order lin3e584_plan lin3e584_row lin3e586_orbit lin3e597_cut lin3e616_small.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e550_first lin3e573_order lin3e584_row lin3e584_plan lin3e586_orbit lin3e616_small lin3e597_cut.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e566_law.thirdBase lin3e566_weight.childWeight.
Local Open Scope nat_scope.
Lemma fourth_account k : 7<=k ->
 totalR (firstAccount k)=capital (profile k 0) (amount k 0).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 exact (proj2 (proj2 (proj2 (start_link k x y ltac:(lia) X Y)))).
Qed.
