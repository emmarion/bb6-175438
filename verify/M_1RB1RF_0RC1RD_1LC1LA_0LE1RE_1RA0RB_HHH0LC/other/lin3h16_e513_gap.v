From L3 Require lin3e223_place lin3e230_cost lin3e230_tight lin3e232_upper lin3e257_budget lin3e38_fin lin3e391_range lin3e42_fast lin3e512_turn lin3e93_sweep lin3h15_base lin3h15_e504_band lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h16_base lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e38_fin lin3e257_budget lin3e230_cost lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e512_turn lin3e232_upper lin3e230_tight lin3e391_range lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token thirdGap lin3e257_div.bill.
From L3 Require Import lin3h15_base lin3h15_e504_update lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_step lin3h16_base lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn.
Local Opaque lin3h15_e504_hist.due fee.
Local Opaque lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation exit_positive := (@lin3h16_e507_seq.exit_positive LINE_).
Definition lock ka d j := far ka d (N.of_nat (j-2)).
Definition saved ka d j := thirdGap (upperP ka) (lock ka d j).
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
Lemma saved_limits ka d j : spanW ka d ->
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat j ->
 Z.of_nat j<=2*saved ka d j /\ saved ka d j<=Z.of_nat j+32*p4 (upperP ka).
Proof.
 unfold spanW,spanT. intros K L. unfold saved. rewrite lock_value.
 destruct (draw_band ka (2*d) d ltac:(lia) ltac:(lia) ltac:(lia)) as [A B].
 destruct (draw_band ka (2*d+1) (S d) ltac:(lia) ltac:(lia) ltac:(lia)) as [C D].
 split.
 - apply lower_at;[exact (regA_PL ka 1 ltac:(lia))|exact L|exact A|exact D].
 - exact (frozen_upper ka j _ _ ltac:(lia) B C).
Qed.
End Line.
