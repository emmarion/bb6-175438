From L3 Require lin3e502_date lin3e503_class lin3e503_high lin3e504_age lin3e504_band lin3e504_hist lin3e506_prefix lin3e511_high lin3e511_scale.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e504_band.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e503_class lin3e503_high lin3e502_date.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e506_prefix lin3e504_age lin3e511_scale lin3e511_high.
Local Open Scope nat_scope.
Theorem paid_age ka d j : spanT d<=ka -> j<=S d ->
 exact_high ka (aged ka j (due ka d)).
Proof.
 intros D J. pose proof (full_window ka d j D J) as W.
 unfold spanT in D. refine (cert_full ka _ _ _ _ ltac:(lia) _ eq_refl W).
 apply aged_band;lia.
Qed.
Theorem all_payments ka : 20<=ka -> paymentChecks ka.
Proof.
 intros K d D. unfold first_date in D.
 assert (L:spanT d<=ka) by (unfold spanT;pose proof (Nat.Div0.mul_div_le (ka-12) 8);lia).
 split.
 - intros Q H. exact (proj1 (paid_age ka d (Q-d) L ltac:(lia))).
 - exact (proj2 (paid_age ka d (2*d+1-d) L ltac:(lia))).
Qed.
