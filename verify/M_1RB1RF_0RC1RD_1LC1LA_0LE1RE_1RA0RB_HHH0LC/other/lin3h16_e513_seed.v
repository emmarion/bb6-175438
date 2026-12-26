From L3 Require lin3e0_fastphi lin3e223_place lin3h15_base lin3h16_e507_seq lin3h16_e512_turn lin3h16_e513_gap.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
Local Transparent lin3e227_relay.balanceAt lin3e512_range.payout.
From L3 Require Import lin3h15_base lin3h16_e507_seq lin3h16_e512_turn lin3h16_e513_gap.
Local Opaque fee.
Local Opaque fee.
Local Opaque lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition firstRow ka j := lastRow ka 0 (N.of_nat (j-2)).
Lemma first_shape ka j :
 firstRow ka j=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka 0),Some (lock ka 0 j)).
Proof. exact (last_shape ka 0 (N.of_nat (j-2))). Qed.
End Line.
