From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e92_crossz lin3e221_blocks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tokens_ten : token_floor 6 10 1.
Proof.
 split;[apply Z.leb_le;vm_compute;reflexivity|].
 intros j H. replace j with 2 by lia. apply Z.leb_le. vm_compute. reflexivity.
Qed.
Lemma enable_twelve : enables 6 12 1.
Proof.
 split;[unfold valOK;vm_compute;discriminate|apply Z.leb_le;vm_compute;reflexivity].
Qed.
Lemma fits_fourteen : fitsK 6 9.
Proof.
 unfold fitsK. change (i0K 6) with 5%nat. unfold PbK.
 pose proof (PZ 6 ltac:(lia)). pose proof (lZ 6 ltac:(lia)). lia.
Qed.
