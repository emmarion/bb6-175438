From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e38_lvl lin3e437_six lin3e336_rows lin3e40_l3 lin3e9_inv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma res_second : residues (secondD 6).
Proof.
 split; [change (Z.of_nat (PL 6 2) mod 4=0);vm_compute;reflexivity|].
 split; [apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 13=c3h 6 -> y mod 4=3).
 assert (E:mZ 13=268435456) by (vm_compute;reflexivity).
 assert (F:c3h 6 mod 4=3) by (vm_compute;reflexivity).
 rewrite E. generalize (c3h 6) F. clear. intros. lia.
Qed.
Local Opaque secondR.
