From L3 Require lin3e223_place lin3e257_div lin3e512_turn lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_range lin3h16_e512_turn.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e257_div.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged lin3e507_seq.fee token.
From L3 Require Import lin3e512_turn lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_range lin3h16_e512_turn.
Local Opaque lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition refund ka d := (Z.to_N (token (upperP ka) (payout ka d) (fee ka d))-2)%N.
Lemma restart_fields ka d G :
 advance ka (2*d+3) (lastRow ka d G)=startRow (S (S d)) (refund ka d).
Proof. rewrite last_shape. unfold refund,payout,exitPay. reflexivity. Qed.
End Line.
