From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_chk lin3e23_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e74_cyc.
Local Open Scope Z_scope.
Definition goodb (m0 : nat) (l : Lv) (Fb : N) : bool :=
  ((4100 <=? Fb)%N && (EvEK (lp l) (xqN (m0 + 2) 0) + 6 * Z.of_nat (lp l) + 20 <=? Z.of_N Fb))%bool.
Lemma goodb_ok m0 l Fb : goodb m0 l Fb = true -> Good m0 l 0 Fb.
Proof. unfold goodb, Good. intro H. apply andb_prop in H as [H1 H2]. split; [apply N.leb_le, H1 | apply Z.leb_le, H2]. Qed.
