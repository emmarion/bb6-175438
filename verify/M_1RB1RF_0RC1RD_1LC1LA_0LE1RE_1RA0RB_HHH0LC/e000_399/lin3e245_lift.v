From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e229_window lin3e28_cert lin3e245_window.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem lifted_front ka k Y : 0<=Y -> lifts3 ka k ->
 Y mod mZ (ka+7)=(-15*Z.of_nat (front3 ka)-26-5*c3h ka) mod mZ (ka+7) ->
 winC (even4 ka) (ka+7) (ka+8) k (Z.to_N Y mod 4^N.of_nat (S (ka+8)))=true.
Proof.
 intros P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S (ka+7))=residue3 ka)%N).
 { unfold residue3. rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S (ka+7)))) with (N.of_nat (S (ka+7))) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S (ka+7))) (Z.to_N Y) (residue3 ka) ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 replace (ka+8)%nat with (S (ka+7)) at 2 by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
