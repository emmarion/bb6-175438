From L3 Require Import e134_to_i06_rear e137_to_e293_walk e21_to_e196_balance e83_to_e105_model.
From Coq Require Import Arith Lia ZArith.
From L3 Require lin3e35_kap lin3e134_tok lin3e477_index lin3e478_seed.
Import lin3e35_kap lin3e36_res lin3e83_law lin3e134_tok lin3e137_cnt lin3e477_index lin3e478_seed lin3e478_ratio.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leftCount m := if Nat.even (cntA m false) then 2 else 1.
Definition tailOffset m : Z := ((if Nat.even m then 19 else 17)+4*Z.of_nat (leftCount m))%Z.
Definition tailSeed m := if Nat.even m then 2*leftCount m else 2*leftCount m-1.
Definition turnsLeft m h := (cntA m false-2*h-leftCount m)/2.
