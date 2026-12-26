From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e579_speed lin3e584_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma row_speed z : speed (S (rowIndex z))=64*2^z.
Proof.
 unfold speed,rowIndex. rewrite !Nat.pow_succ_r by lia. lia.
Qed.
