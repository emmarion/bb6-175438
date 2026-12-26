From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e83_law lin3e308_gate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition meter ka A Q := amount ka (indexAt A Q) (waitingAt A Q).
Lemma narrow_band :
 160*1021*meter 5 8 203 < 2^pK 5 /\
 4*2^pK 5 <= 15*256*1021*meter 5 8 203.
Proof.
 split;[apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity.
Qed.
