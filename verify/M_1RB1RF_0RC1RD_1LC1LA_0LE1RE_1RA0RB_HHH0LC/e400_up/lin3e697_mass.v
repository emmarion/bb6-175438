From L3 Require lin3e27_geo lin3e38_fin lin3e38_k2 lin3e504_hist lin3e547_product.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e504_hist lin3e547_product.
Local Open Scope Z_scope.
Local Opaque increase startMass limitMass lin3e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
Local Transparent startMass limitMass.
Local Strategy expand [startMass limitMass].
Lemma initial_eq k : startMass k=vL lam2 (kap2K k) (due k 0%nat).
Proof. reflexivity. Qed.
Lemma final_eq k : limitMass k=vL lam2 (kap2K k) (M2K k).
Proof. reflexivity. Qed.
