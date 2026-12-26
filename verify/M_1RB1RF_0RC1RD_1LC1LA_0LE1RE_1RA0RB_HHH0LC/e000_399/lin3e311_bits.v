From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Lemma transfer_bits :
 2^153*lamT 0^Z.of_nat (78-1)<=muL (lamT 0)^Z.of_nat (78-1) /\ 2^105<=lamT 0^3.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma refusal_bits :
 2^47*lamT 1^Z.of_nat 24<=muL (lamT 1)^Z.of_nat 24 /\ 2^1775<=lamT 1^Z.of_nat 12.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma visit_bits : lamT 1<=2^148 /\ lamT 2<=2^596.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
