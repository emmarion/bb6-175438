From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e309_factors lin3e308_gate.
Local Open Scope Z_scope.
Lemma base_bits :
 2^8400*amount 6 5108 1275<=base_power 6<=2^8401*amount 6 5108 1275.
Proof. split;apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Lemma transfer_bits :
 2^633*lamT 0^317<=muL (lamT 0)^317 /\ 2^107<=lamT 0^3.
Proof. split;apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Lemma refusal_bits :
 2^205*lamT 1^103<=muL (lamT 1)^103 /\ 2^7398<=lamT 1^50.
Proof. split;apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Lemma growth_bits :
 lamT 0<=2^36 /\ lamT 1<=2^148 /\ lamT 2<=2^596 /\ lamT 3<=2^2388.
Proof. repeat split;apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
