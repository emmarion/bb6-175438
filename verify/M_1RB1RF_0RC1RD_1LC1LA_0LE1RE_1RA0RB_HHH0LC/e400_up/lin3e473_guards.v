From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e115_entry lin3e92_crossz lin3e92_inv lin3e89_climb lin3e221_blocks lin3e220_front lin3e363_gap lin3e362_gate.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma seven_gates : can_enter 7 1.
Proof.
 unfold can_enter. split;[apply Z.leb_le;vm_compute;reflexivity|].
 split;[unfold valOK;vm_compute;discriminate|apply Z.leb_le;vm_compute;reflexivity].
Qed.
Lemma seven_permit : permit3 7 (i8K 7 1).
Proof.
 split;[apply vOKh_ok;vm_compute;reflexivity|].
 split;[apply Z.leb_le;vm_compute;reflexivity|].
 unfold bandR, remT. rewrite (KR_val 7 ltac:(lia)). vm_compute. reflexivity.
Qed.
Lemma seven_exceeds : exceeds 7 1.
Proof.
 unfold exceeds,remT. rewrite (KR_val 7 ltac:(lia)). apply Z.leb_le. vm_compute. reflexivity.
Qed.
Lemma seven_tokens : token_floor 7 10 1.
Proof.
 split;[apply Z.leb_le;vm_compute;reflexivity|].
 intros j H. replace j with 2 by lia. apply Z.leb_le. vm_compute. reflexivity.
Qed.
Lemma seven_enable : enables 7 12 1.
Proof.
 split;[unfold valOK;vm_compute;discriminate|apply Z.leb_le;vm_compute;reflexivity].
Qed.
Lemma seven_fits : fitsK 7 9.
Proof.
 unfold fitsK. change (i0K 7) with 5%nat. unfold PbK.
 pose proof (PZ 7 ltac:(lia)). pose proof (lZ 7 ltac:(lia)). lia.
Qed.
