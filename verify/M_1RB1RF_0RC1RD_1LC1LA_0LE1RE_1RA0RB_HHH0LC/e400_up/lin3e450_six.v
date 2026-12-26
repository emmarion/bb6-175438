From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fits_tail6 : fitsK 6 7840.
Proof.
 unfold fitsK. assert (P:Z.of_nat (PbK 6)=31400%Z) by (vm_compute;reflexivity).
 assert (B:Z.of_nat 7840=7840%Z) by (vm_compute;reflexivity).
 change (i0K 6) with 5. split;lia.
Qed.
