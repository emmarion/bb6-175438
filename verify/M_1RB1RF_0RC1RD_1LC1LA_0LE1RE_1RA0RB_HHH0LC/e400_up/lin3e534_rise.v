From L3 Require lin3e213_train lin3e216_room lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3r13_psi.psi p4.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass.
From L3 Require Import lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma paid_large p z x : p+2<=z -> (p4 (S z)<=x)%Z ->
 (64*p4 p<=Z.of_nat (Z.to_nat x))%Z.
Proof.
 intros B M. pose proof (compare_p4 (p+3) (S z) ltac:(lia)) as H.
 replace (p+3) with (S (S (S p))) in H by lia. rewrite !fourS in H. rewrite fourS in M.
 pose proof (four_pos p). rewrite Z2Nat.id by lia. lia.
Qed.
