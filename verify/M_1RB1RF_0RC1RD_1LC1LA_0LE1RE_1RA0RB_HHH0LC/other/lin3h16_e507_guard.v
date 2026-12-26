From L3 Require lin3e223_place lin3e224_cross lin3e229_hit lin3e255_tick lin3e257_gate lin3e28_cert lin3e35_kap lin3h15_base lin3h16_e507_bill lin3h16_e507_seq.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e255_tick lin3e257_gate lin3e229_hit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e35_kap lin3e229_hit lin3e224_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base lin3h16_e507_bill lin3h16_e507_seq.
Section Line.
Context {LINE_ : Line}.
Local Notation charge_window := (@lin3h16_e507_bill.charge_window LINE_).
Local Notation fee_hit := (@lin3h16_e507_seq.fee_hit LINE_).
Theorem fee_land ka d a h k u :
 (6<=ka)%nat -> (40+16*(2*d+3)<=12*ka)%nat -> (2*S h<=P0K ka)%nat ->
 (lands (root ka a h k) u (fee ka d) <->
  (0<=realHit ka d u /\ 2*realHit ka d u<=5*4^Z.of_nat (qHigh ka)) /\
  accepts ka d a h k=true).
Proof.
 intros K H L.
 change (lands (root ka a h k) u (fee ka d)) with (0<=hitValue (upperP ka) u (Z.of_N (fee ka d)) /\
    2*hitValue (upperP ka) u (Z.of_N (fee ka d))<=5*4^Z.of_nat (qHigh ka) /\
    winC (qHigh ka) a h k
     (Z.to_N (hitValue (upperP ka) u (Z.of_N (fee ka d))) mod 4^N.of_nat (S h))=true).
 rewrite (fee_hit ka d u K H).
 split.
 - intros (P & A & X). rewrite (charge_window ka d a h k u K L P) in X. tauto.
 - intros ((P & A) & X). rewrite (charge_window ka d a h k u K L P). tauto.
Qed.
End Line.
