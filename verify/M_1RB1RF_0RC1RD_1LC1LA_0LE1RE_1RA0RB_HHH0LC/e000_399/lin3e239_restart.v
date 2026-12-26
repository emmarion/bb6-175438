From L3 Require lin3e221_start lin3e227_first lin3e227_relay lin3e228_five lin3e228_loop lin3e228_two lin3e229_five lin3e229_test lin3e229_trails lin3e229_window lin3e231_known lin3e232_contact lin3e232_guards lin3e232_short.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e228_loop lin3e228_two lin3e229_test.
Import ListNotations.
From L3 Require Import lin3e221_start lin3e227_first lin3e228_five lin3e229_five lin3e229_window lin3e229_trails lin3e231_known lin3e232_guards lin3e232_contact lin3e232_short.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop lin3e228_free.Aligned balanceAt passesU lin3e230_fire.third.
Local Opaque twoTurns lin3e229_facts.fits lin3e229_facts.highLast placedL.
Lemma guards56 L y b Rt c40 :
 reserve 1 y b Rt ->
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 ->
 let st:=twoTurns 5 25 4 (placedL 5 17 2 y) in
 passesU 5 3 (balanceAt 5 41 8) st /\ tooShort 5 st.
Proof.
 intros Reserve I st.
 destruct (two_turns 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 2
    room56 window40 (le_n _) ltac:(change (1<=34);lia) Logic.I I)
   as (_ & _ & c48 & c56 & X & Y & A & B).
 destruct (three_trails 5 3 25 4 2 (placedL 5 17 2 y) ltac:(lia) four_lifts Logic.I
   window40_long (le_n _) ltac:(change (2<=34);lia) (proj1 I) (proj1 A) (proj1 B)) as (H & F).
 destruct (train_guards 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B)) as (U & S0a & D).
 exact (conj H S0a).
Qed.
