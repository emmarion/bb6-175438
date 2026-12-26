From L3 Require lin3e223_place lin3e288_reserve lin3e505_clock lin3e512_turn lin3h15_base lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e527_four lin3h17_e546_gate lin3h18_cycle lin3h20_cycle lin3x03_pay lin3x03_u_e595_bills.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e505_clock lin3h15_base lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e527_four lin3h17_e546_gate lin3h18_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h20_cycle.
Section Line.
Context {LINE_ : Line}.
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma start_three ka d G z :
 6<=ka -> matureLine ka -> rootLimit ka (2*d+3) -> ordinary (2*d) (startRow d G) -> rich (upperP ka) G ->
 bills ka (2*d) 3 (line ka (2*d) (startRow d G) z) (line ka (2*d+3) (lastRow ka d G) z) /\
 rowReady ka d G.
Proof.
 intros K ML H O R.
 destruct (priced_bills ka (2*d) 3 _ z _ z K ML H O (start_funds ka d G ltac:(lia) R) (three_calls ka d G z)) as (B & O' & F').
 exact (conj B (conj R (conj O' F'))).
Qed.
End Line.
