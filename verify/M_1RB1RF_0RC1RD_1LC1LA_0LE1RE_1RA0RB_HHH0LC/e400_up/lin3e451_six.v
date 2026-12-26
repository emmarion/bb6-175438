From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e137_cnt.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma tail_size6 : cntA 3 false=2*3488+2*434+2.
Proof.
 change (S (kL 3)=2*3488+2*434+2). destruct kL_vals as (_ & _ & _ & C & _).
 apply Nat2Z.inj. rewrite Nat2Z.inj_succ,C. vm_compute. reflexivity.
Qed.
