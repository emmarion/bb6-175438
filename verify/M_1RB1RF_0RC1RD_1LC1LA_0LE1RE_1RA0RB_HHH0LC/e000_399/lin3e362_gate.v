From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e89_pop lin3e83_law lin3e92_crossz lin3e115_entry.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition can_enter ka a :=
 0<=tok1 ka (i4K ka a)-2-roomK ka (a+2) /\
 valOK ka (i6K ka a) 2 /\ capK ka<=tokJ ka (i6K ka a) 2.
Lemma gates_six : can_enter 6 1.
Proof.
 unfold can_enter. split;[apply Z.leb_le;vm_compute;reflexivity|].
 split;[unfold valOK;vm_compute;discriminate|apply Z.leb_le;vm_compute;reflexivity].
Qed.
