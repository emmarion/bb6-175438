From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e221_start lin3e227_first lin3e227_relay lin3e228_five lin3e228_free lin3e228_loop lin3e228_two lin3e229_facts lin3e229_five lin3e229_trails lin3e229_window lin3e231_known lin3e232_contact lin3e232_guards lin3e233_five lin3e234_paid lin3e234_scale lin3e236_measure lin3e353_class lin3e353_low lin3e353_over lin3e38_k2 lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e9_inv lin3e38_k2 lin3e227_relay lin3e228_free lin3e228_loop lin3e228_two lin3e229_facts lin3e236_measure lin3e221_start lin3e202_blank lin3e227_first lin3e228_five lin3e229_five lin3e229_window lin3e229_trails lin3e231_known lin3e232_guards lin3e232_contact lin3e234_paid lin3e234_scale.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop Aligned balanceAt lin3e229_test.passesU lin3e230_fire.third.
Local Opaque even3 lin3e235_resume.keep3 lin3e236_deposit.depositSize lin3e236_back.issued lin3e236_turns.triple lin3e236_back.stored3 lin3e236_push.after3 lin3e236_fresh.freshL.
Local Opaque lin3e236_turns.ready4 twoTurns fits highLast placedL.
Local Opaque lin3e238_merge.at4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4.
Local Opaque lin3e239_point.stopped4 lin3e242_down.fell4.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop Aligned balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 lin3e241_size.odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop Aligned balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 lin3e241_size.odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones.
Local Opaque lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd.
From L3 Require Import lin3e353_low lin3e353_over lin3e353_class lin3e229_trails lin3e233_five lin3e236_measure lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque preciseOver MeasuredAt Classified lin3e98_frz0.Nfz.
Lemma low_five : low_res 5.
Proof.
 change (forall y,(y mod mZ 10=c2K 5 -> y mod 4=3)%Z).
 assert (E:mZ 10=4194304%Z) by (vm_compute;reflexivity).
 assert (F:c2K 5=3787427%Z) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Theorem track_five L y b Rt c40 :
 lin3e231_known.reserve 1 y b Rt ->
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 ->
 (16*p4 (even3 1)<=Z.of_nat b)%Z ->
 exists dst,
 let st:=twoTurns 5 25 4 (placedL 5 17 2 y) in
 Aligned 5 41 8 st /\ fits 5 (balanceAt 5 41 8) st /\
 Classified 5 (balanceAt 5 41 8) st y /\
 preciseOver 1 count5 28 41 8 L st y b lin3e202_blank.beyond dst /\ c40 -[L3]->+ dst.
Proof.
 intros Reserve I High.
 destruct (two_turns 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 2
    room56 window40 (le_n _) ltac:(change (1<=34);clear;lia) Logic.I I)
   as (_ & _ & c48 & c56 & X & Y & A & B).
 destruct (three_trails 5 3 25 4 2 (placedL 5 17 2 y) ltac:(clear;lia) four_lifts Logic.I
   window40_long (le_n _) ltac:(change (2<=34);clear;lia) (proj1 I) (proj1 A) (proj1 B)) as (H & F).
 destruct (train_guards 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B)) as (U & S0a & D).
 pose proof (classify_train 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B) low_five) as Cl.
 destruct (measured_loop 1 count5 28 41 8 L Rt _ c56 y 3 B F H U) as (dst & Run & T).
 pose proof (reserve_tail _ _ _ _ Reserve) as Gap.
 assert (Paid:paid3 1<=b) by (clear - Gap;pose proof (paid3_eq 1);lia).
 destruct (precise_down 1 count5 28 41 8 L Rt _ y b lin3e202_blank.beyond dst 3
    (split_tail _ _ _ _ (proj2 (proj2 Reserve)) Gap) Paid High H S0a D T) as (v & W & E).
 exists v. split;[exact (proj1 B)|]. split;[exact F|]. split;[exact Cl|]. split;[exact E|].
 exact (progress_trans _ _ _ _ X (progress_trans _ _ _ _ Y (progress_trans _ _ _ _ Run W))).
Qed.
