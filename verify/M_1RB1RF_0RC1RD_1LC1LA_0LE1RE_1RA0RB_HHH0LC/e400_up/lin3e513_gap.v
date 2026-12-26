From L3 Require lin3e223_place lin3e230_cost lin3e230_tight lin3e257_budget lin3e257_div lin3e38_fin lin3e504_band lin3e504_update lin3e505_pay lin3e505_step lin3e507_seq lin3e512_range lin3e512_turn.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_update lin3e504_band lin3e223_place lin3e38_fin lin3e257_div lin3e257_budget lin3e230_cost.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_step lin3e505_pay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e507_seq lin3e512_range.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged fee token.
From L3 Require Import lin3e512_turn lin3e230_tight.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged payout fee token thirdGap bill.
Definition lock ka d j := far ka d (N.of_nat (j-2)).
Definition saved ka d j := thirdGap (upperP ka) (lock ka d j).
Definition cost ka d := bill (upperP ka) (payout ka d) (fee ka d)/15.
Definition rest ka d j := saved ka d j-cost ka d.
Lemma lock_value ka d j :
 lock ka d j=frozen (upperP ka) j (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [lock far lastRow advance startRow localNext snd frozen exitPay].
 reflexivity.
Qed.
Lemma draw_band ka Q i : (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (i<=Q)%nat ->
 0<=exitPay ka Q i /\ 4*exitPay ka Q i<=4^Z.of_nat (upperP ka).
Proof.
 intros K H I. split;[exact (exit_positive _ _ _ K H I)|].
 rewrite <-mark_out by exact K. unfold mark.
 pose proof (proj1 (proj2 (written_band ka (S Q) i K H ltac:(lia)))).
 unfold D02K in *. lia.
Qed.
