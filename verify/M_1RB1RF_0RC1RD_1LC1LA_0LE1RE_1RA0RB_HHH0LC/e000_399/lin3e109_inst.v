From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e109_cst lin3e54_e3end lin3e64_end.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma l4_g : gOf 4 482 = Z.of_N z3_g2.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
Lemma l5_g : gOf 5 1953 = Z.of_N e4b_g2.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
Lemma l5_h : hOf 5 1953 = Z.of_N e4_h.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
