From L3 Require lin3e0_fastphi lin3e223_place lin3e512_turn lin3h15_base lin3h15_e505_step lin3h16_e507_seq.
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
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e512_turn lin3h15_base lin3h15_e505_step lin3h16_e507_seq.
Local Opaque lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation phase_fee := (@lin3h16_e507_seq.phase_fee LINE_).
Definition lastRow ka d G :=
 advance ka (2*d+2) (advance ka (2*d+1) (advance ka (2*d) (startRow d G))).
Definition far ka d G :=
 match snd (lastRow ka d G) with Some f=>f | None=>0%N end.
Lemma last_shape ka d G :
 lastRow ka d G=(S (S d),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka d),Some (far ka d G)).
Proof.
 assert (B:exists g, advance ka (2*d) (startRow d G)=
    (S d,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some g,None)) by (eexists;reflexivity).
 destruct B as [g E]. unfold far,lastRow. rewrite E.
 destruct (phase_fee ka d (6*lin3e0_fastphi.LpF (upperP ka))%N g) as [f F].
 unfold phaseThree in F. rewrite F. reflexivity.
Qed.
End Line.
