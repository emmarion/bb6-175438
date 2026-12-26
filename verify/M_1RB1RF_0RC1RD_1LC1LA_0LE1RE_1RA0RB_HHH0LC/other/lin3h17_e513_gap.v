From L3 Require lin3e223_place lin3e257_div lin3h15_base lin3h16_e507_seq lin3h16_e512_range lin3h16_e513_gap.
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
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee token lin3e230_cost.thirdGap bill.
From L3 Require Import lin3h15_base lin3h16_e507_seq lin3h16_e512_range lin3h16_e513_gap.
Local Opaque lin3h15_e504_hist.due fee.
Local Opaque lin3h15_e504_hist.due payout fee.
Section Line.
Context {LINE_ : Line}.
Definition cost ka d := bill (upperP ka) (payout ka d) (fee ka d)/15.
Definition rest ka d j := saved ka d j-cost ka d.
End Line.
