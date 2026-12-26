From L3 Require lin3e53_q3d.
From L3 Require Import lin3e56_k5.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_chk lin3e23_end lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma l5_size : Z.of_N (lin3e53_q3d.q3_Fb - 4) + 4 ^ Z.of_nat 3924 + 16 ^ Z.of_nat (lp lv5) <= EvEK (lp lv5) (lin3e23_end.x0N (3 + 2)).
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
