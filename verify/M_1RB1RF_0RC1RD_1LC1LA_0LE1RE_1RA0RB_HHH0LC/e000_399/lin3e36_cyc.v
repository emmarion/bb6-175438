From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_law lin3e30_e2c lin3e35_kap lin3e35_cst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma hu16_K ka : 0 <= U16' (PK ka).
Proof. rewrite U16'_fast. apply hu16c_gen. lia. Qed.
