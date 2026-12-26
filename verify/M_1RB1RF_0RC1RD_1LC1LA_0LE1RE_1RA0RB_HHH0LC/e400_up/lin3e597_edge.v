From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e573_guard lin3e584_plan lin3e596_reserve lin3e20_zone lin3e565_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_height k :
 altitude k 1=nextHeight k+6*Pnx (thirdSize k)+17.
Proof. exact (successive_height (Pnx (thirdSize k)) (nextHeight k)). Qed.
