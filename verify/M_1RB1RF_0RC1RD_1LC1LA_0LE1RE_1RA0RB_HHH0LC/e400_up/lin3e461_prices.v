From Coq Require Import List Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e374_dates lin3e446_band lin3e446_rise lin3e446_cuts.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque remB level_weight v800 kap2K.
Lemma ratio6 i :
 1*vL lam2 (kap2K 6) (remB 6 false 24 (800+i))=lam2^Z.of_nat i*v800.
Proof.
 rewrite Z.mul_1_l,read_weight,(weight_later 6 false 24 800 i ltac:(lia) ltac:(lia) (exp_six 800)),anchor.
 reflexivity.
Qed.
