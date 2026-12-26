From L3 Require lin3b1_jump lin3e19_cert lin3e36_deb lin3e575_gate lin3e582_route lin3e772_chain lin3r13_psi lin3t_round.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_deb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e582_route.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e570_row.rowPrice.
From L3 Require Import lin3e575_gate lin3e772_chain.
Local Open Scope Z_scope.
Theorem margin_ready n Y :
 0<=Y -> 15*Y+15<=44*4^Z.of_nat n ->
 acceptsFrozen n Y -> childReady n Y.
Proof.
 intros B T [w W] P rho g H A R G E. subst n.
 destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & J).
 assert (U:(15*Z.to_N Y+15<=44*4^N.of_nat (S P))%N).
 { apply N2Z.inj_le. rewrite N2Z.inj_add,!N2Z.inj_mul,Z2N.id by exact B.
   rewrite N2Z.inj_pow,nat_N_Z. exact T. }
 assert (V:Z.of_N (Z.to_N Y)=(psi (FE (S P) tE) rho-Z.of_N g+(4*Z.of_nat (S P)+8))%Z).
 { rewrite Z2N.id by exact B. symmetry. exact E. }
 exact (frozen_child_margin P rho g _ y (Z.to_N Y) w w 0 A ltac:(lia) G D J V U W).
Qed.
