From L3 Require lin3e223_place lin3e257_budget lin3e288_reserve lin3e512_turn lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e257_budget.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e512_turn.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token lin3e512_range.payout lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e288_reserve.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Transparent lin3e257_div.bill.
From L3 Require Import lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
Local Opaque lin3h16_e507_seq.fee.
Local Opaque lin3h16_e507_seq.fee.
Local Opaque lin3h15_e504_hist.due lin3h16_e507_seq.fee.
Local Opaque lin3h16_e507_seq.fee.
Local Opaque lin3h16_e507_seq.fee.
Local Opaque lin3h16_e507_seq.fee.
Local Opaque lin3h16_e507_seq.fee.
Local Opaque lin3h16_e507_seq.fee lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Opaque lin3e257_div.bill.
Lemma far_save ka d G :
 far ka d G=save (upperP ka) G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [far lastRow advance startRow localNext snd save hold exitPay].
 reflexivity.
Qed.
End Line.
