From L3 Require lin3e502_date lin3e506_prefix lin3e508_gate lin3e509_open lin3e510_bridge lin3e510_size.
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
From L3 Require Import lin3e506_prefix lin3e508_gate lin3e509_open lin3e510_bridge.
Local Open Scope nat_scope.
Theorem all_children ka : 20<=ka -> children ka.
Proof.
 intros K Q B. unfold first_date in B.
 assert (D:8*S Q<=ka-12) by (pose proof (Nat.Div0.mul_div_le (ka-12) 8);lia).
 unfold childCheck. exists (lin3e510_size.widthR (18+4*Q)-1).
 exact (child_all ka (36+8*Q) (9+2*Q) (18+4*Q) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem all_lower ka : 20<=ka -> lowerChecks ka.
Proof. intro K. exact (proj2 (lower_children ka K) (all_children ka K)). Qed.
