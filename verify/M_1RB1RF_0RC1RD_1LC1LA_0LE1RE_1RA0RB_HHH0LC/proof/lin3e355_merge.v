From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e121_to_e202_path e210_to_e690_price e35_to_e702_origin e37_to_e127_toti.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e20_zone lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e212_merge.
Import lin3e35_kap lin3e38_l1c lin3e220_merge lin3e212_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bill_zero ka i j : (3<=ka)%nat -> billM ka i j mod 4=0.
Proof.
 intro K. unfold billM,lin3e212_merge.debit.
 replace (PEof (PK ka)) with (2*S (PK ka)+2)%nat by (unfold PEof;lia).
 rewrite (psiE0_K ka K). unfold PEc,PK. lia.
Qed.
