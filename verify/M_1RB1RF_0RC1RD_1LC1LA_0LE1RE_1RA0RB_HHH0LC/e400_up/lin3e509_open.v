From L3 Require lin3e502_date lin3e506_prefix lin3e508_gate lin3e509_merge.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e502_date.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e506_prefix lin3e508_gate lin3e509_merge.
Local Open Scope nat_scope.
Theorem paid_merges ka Q :
 20<=ka -> Q<first_date ka -> mergeChecks ka Q.
Proof.
 intros K Q0. unfold first_date in Q0.
 assert (B:8*Q<ka-12) by (apply Nat.mul_lt_mono_pos_l with (p:=8) in Q0;[pose proof (Nat.mul_div_le (ka-12) 8 ltac:(lia));lia|lia]).
 unfold mergeChecks. cbv zeta. split;apply uniform_merge;lia.
Qed.
Definition children ka := forall Q, Q<first_date ka -> childCheck ka Q.
Theorem lower_children ka : 20<=ka -> (lowerChecks ka <-> children ka).
Proof.
 intro H. rewrite (lower_iff_checks ka H). split.
 - intros L Q D. exact (proj2 (L Q D)).
 - intros L Q D. exact (conj (paid_merges ka Q H D) (L Q D)).
Qed.
