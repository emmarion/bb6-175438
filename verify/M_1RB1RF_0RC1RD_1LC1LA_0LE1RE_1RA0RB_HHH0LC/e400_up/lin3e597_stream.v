From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e39_inst lin3e288_reserve lin3e42_fast lin3e549_fee lin3e549_error lin3e550_first lin3e41_fin lin3e514_deficit lin3e437_six lin3e554_source lin3e562_history lin3e565_pass lin3e565_seed lin3e566_stream lin3e566_core lin3e565_tail lin3e596_hit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastAt.
Lemma rich_regular k x u :
 6<=k -> firstPrice k x -> u mod 4=1 -> u+3<x ->
 rich (upstairs k) (nextGap k u).
Proof.
 intros K X U H. destruct (regular_lands3 k x u K X H U) as [h L].
 exact (rich_return (upstairs k) (lastAt k (u+3)) (askingFee k u) (regA_PL k 2 ltac:(lia))
    (proj1 (regular_last k x (u+3) K X H)) (proj1 (proj2 L))).
Qed.
Local Open Scope Z_scope.
Lemma paid_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (localDate h+3<x)%nat ->
 payable4 (secondD k) (coreAt k h).
Proof.
 intros K X H. destruct (pay_cycle k h) as (A & B & C & D).
 unfold payable4. cbv zeta. change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T,<-A,<-B,<-C,<-D.
 exact (conj (proj1 (regular_last k x (localDate h) K X ltac:(lia)))
   (conj (regular_last k x (S (localDate h)) K X ltac:(lia))
    (conj (proj1 (regular_last k x (S (S (localDate h))) K X ltac:(lia)))
          (proj1 (regular_last k x (localDate h+3) K X H))))).
Qed.
Theorem ready_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 rowReady (secondD k) (initialUpper k) h.
Proof.
 intros K X H.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (proj1 (third_tail x ltac:(lia))) as T.
 assert (A:(localDate (S h)+3<x)%nat) by (unfold localDate,thirdDate in *;lia).
 assert (B:(localDate h+3<x)%nat) by (unfold localDate in *;lia).
 assert (U:(localDate h mod 4=1)%nat) by
   (symmetry;apply (Nat.mod_unique _ _ (1+h));unfold localDate;lia).
 assert (D:LvD (secondD k)) by exact (lvg3_T k ltac:(lia)).
 unfold rowReady,cycleReady. split;[exact D|].
 split;[exact (regA_PL k 2 ltac:(lia))|]. split;[exact (paid_regular k x h K X B)|].
 rewrite <-step_core by exact (proj1 (proj2 D)). rewrite <-gap_cycle.
 exact (conj (paid_regular k x (S h) K X A) (rich_regular k x (localDate h) K X U B)).
Qed.
