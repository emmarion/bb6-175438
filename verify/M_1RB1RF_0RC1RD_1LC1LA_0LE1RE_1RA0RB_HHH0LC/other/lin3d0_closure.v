From L3 Require lin3k_phi lin3w_episodes.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Local Open Scope nat_scope.
Definition enc := lin3k_phi.enc.
Lemma fw_walk L : forall W Y, walk L W = Some Y -> lin3w_episodes.fw L W = Y.
Proof.
  induction L as [|t L IH]; intros W Y H; cbn [walk] in H.
  - inversion H. reflexivity.
  - destruct (andb (2 <=? t) (nz W)); [|discriminate]. unfold lin3w_episodes.fw. cbn [fold_left]. apply IH. exact H.
Qed.
Lemma fw_app K1 K2 W : lin3w_episodes.fw (K1 ++ K2) W = lin3w_episodes.fw K2 (lin3w_episodes.fw K1 W).
Proof. unfold lin3w_episodes.fw. apply fold_left_app. Qed.
