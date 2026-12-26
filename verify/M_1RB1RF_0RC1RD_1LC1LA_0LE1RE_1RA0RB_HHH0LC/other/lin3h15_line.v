From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3h15_base.
Lemma mature_origin ka : ka<=17 -> @matureLine true ka.
Proof. intro H. right. exact H. Qed.
