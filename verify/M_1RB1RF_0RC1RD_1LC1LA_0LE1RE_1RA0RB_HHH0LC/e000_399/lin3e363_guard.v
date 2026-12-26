From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e115_entry lin3e92_inv lin3e89_climb lin3e220_front.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma permit_six : permit3 6 (i8K 6 1).
Proof.
 split;[apply vOKh_ok;vm_compute;reflexivity|].
 split;[apply Z.leb_le;vm_compute;reflexivity|].
 unfold bandR, remT. rewrite (KR_val 6 ltac:(lia)). vm_compute. reflexivity.
Qed.
