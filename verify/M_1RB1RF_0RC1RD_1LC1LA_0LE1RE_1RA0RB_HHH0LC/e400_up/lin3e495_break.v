From L3 Require lin3e224_class lin3e38_k2 lin3e495_class lin3e92_inv lin3e9_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e92_inv lin3e9_inv lin3e224_class lin3e38_k2 lin3e495_class.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma relay_precision r :
 shift_exp (12+8*r) (1+2*r) = 34+16*Z.of_nat r.
Proof. unfold shift_exp. lia. Qed.
Theorem relay_residue ka r : (3<=ka)%nat ->
 (balanced ka (remT ka (12+8*r) (2+(1+2*r))) mod mZ (ka+5)=c2K ka <->
  (ka<=11+8*r)%nat).
Proof.
 intro K. rewrite upper_class_exact by (try exact K;rewrite relay_precision;lia).
 unfold largeExp. lia.
Qed.
Local Opaque lin3e35_kap.PK lin3e35_kap.P0K remT balanced.
