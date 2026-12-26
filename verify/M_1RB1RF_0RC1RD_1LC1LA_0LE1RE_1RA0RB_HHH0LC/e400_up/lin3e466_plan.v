From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e465_sweep lin3e466_split lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition marks6 := cap_classes (PL 6 2) 10.
Definition after_marks : cst := (KE,1,1,35580137%N,999992400%Z).
Lemma test_marks : cchk after_high marks6=Some after_marks.
Proof. vm_compute. reflexivity. Qed.
Lemma marks_free : Forall fzI marks6.
Proof. unfold marks6,cap_classes. cbn [repeat app]. repeat constructor. Qed.
