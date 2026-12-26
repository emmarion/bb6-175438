From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e28_cert.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma wider : winC (2*S (PK 6)+2) 10 11 0 4369085=true.
Proof. vm_compute. reflexivity. Qed.
