From L3 Require lin3e522_turn lin3e534_size.
From Coq Require Import Arith Lia NArith ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_turn.
Local Open Scope Z_scope.
Local Transparent stretched.
From L3 Require Import lin3e534_size.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
Lemma low_terms d j :
 baseLo d j=285+ageSmall d j+4*ageSmall (d+2) j /\
 baseHi d j=ageHigh d j+4*ageHigh (d+2) j.
Proof. unfold baseLo,baseHi,ageSmall,ageHigh,crossAge. split;ring. Qed.
