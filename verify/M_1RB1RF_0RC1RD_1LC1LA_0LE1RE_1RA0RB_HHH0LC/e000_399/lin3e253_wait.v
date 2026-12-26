From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_class.
Import ListNotations.
From L3 Require Import lin3e228_loop lin3e243_range lin3e245_fire lin3e251_deposit lin3e246_five lin3e251_size lin3e253_space lin3e253_merge lin3e252_class lin3e253_offer.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wait_step ka b v : 3<=ka -> allows4 ka v -> pre4 ka (waiting4 ka b) ->
 acts4 ka v (waiting4 ka b) (advance4 ka v (waiting4 ka b)) /\
 pre4 ka (advance4 ka v (waiting4 ka b)).
Proof.
 intros K H P. split.
 - intro X. exact (proj1 (merge4 ka b v X K P H)).
 - exact (proj2 (merge4 ka b v 0%N K P H)).
Qed.
Lemma double256 : front4 5+front4 5+6<=scale256.
Proof.
 pose proof size256. pose proof child_size5.
 unfold fourthSize in H0. unfold front4. lia.
Qed.
Lemma window384 : window 5 369 90 17.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
