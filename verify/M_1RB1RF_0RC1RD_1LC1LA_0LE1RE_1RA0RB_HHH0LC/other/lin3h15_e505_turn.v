From L3 Require lin3e223_place lin3e257_budget lin3e38_fin lin3e503_class lin3e503_direct lin3e503_high lin3e503_land lin3h15_base lin3h15_e504_band lin3h15_e504_class lin3h15_e505_pay.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin lin3e257_budget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e503_class lin3e503_high.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3h15_base lin3h15_e504_class lin3h15_e504_band lin3h15_e505_pay.
Section Line.
Context {LINE_ : Line}.
Local Notation marker_class := (@lin3h15_e504_class.marker_class LINE_).
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Definition legacy ka Q (v:fields) :=
 let '(m,G,a,b):=v in
 (forall j, j<=m -> Q<first_date ka+j ->
   full_land (upperP ka) (Z.to_N (exitPay ka Q j))) /\
 match a with
 | None=>True
 | Some _=> Q<first_date ka+m -> merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 end.
Lemma paid_since ka Q j :
 6<=ka -> 40+16*S Q<=12*ka -> first_date ka+j<=Q ->
 exact_high ka (exitPay ka Q j).
Proof.
 intros K H L. rewrite <-(mark_out ka Q j K). apply class_full;[lia|apply written_band;lia|].
 exact (proj2 (marker_class ka (S Q) j K ltac:(lia)) ltac:(lia)).
Qed.
End Line.
