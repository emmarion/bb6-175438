From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e38_k2 lin3e257_measured.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e9_inv lin3e123_tg lin3e223_place lin3e336_rows.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wide_end_ok P g :=
 inGZ g (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+4)).
Lemma res6 : residues (lowD 6 3).
Proof.
 split; [change (Z.of_nat (upperP 6) mod 4=0);vm_compute;reflexivity|]. split; [apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 11=c2K 6 -> y mod 4=3).
 assert (E:mZ 11=16777216) by (vm_compute;reflexivity).
 assert (F:c2K 6 mod 4=3) by (vm_compute;reflexivity).
 rewrite E. generalize (c2K 6) F. clear. intros. lia.
Qed.
