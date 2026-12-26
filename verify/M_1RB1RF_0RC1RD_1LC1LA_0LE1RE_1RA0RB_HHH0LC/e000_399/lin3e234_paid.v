From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e197_span lin3e202_blank lin3e213_train lin3e221_start lin3e227_first lin3e227_relay lin3e227_start lin3e228_five lin3e228_free lin3e228_loop lin3e228_two lin3e229_facts lin3e229_five lin3e229_trails lin3e229_window lin3e230_loop lin3e231_known lin3e232_contact lin3e232_guards lin3e232_train lin3e233_five lin3e233_pass lin3e233_pass3 lin3e82_tok lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e82_tok lin3e213_train lin3e202_blank lin3e221_start lin3e227_relay lin3e227_first lin3e228_free lin3e228_loop lin3e228_two lin3e229_window lin3e229_facts lin3e229_trails lin3e228_five lin3e229_five lin3e230_loop lin3e232_train lin3e232_guards lin3e231_known lin3e232_contact lin3e233_pass3 lin3e233_pass lin3e227_start lin3e233_five lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid3 n := Z.to_nat (p4 (span3 n)).
Lemma paid3_eq n : Z.of_nat (paid3 n)=p4 (span3 n).
Proof. unfold paid3. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos (span3 n));lia]. Qed.
Definition far3 n b r := [S0]^^(b-paid3 n) *> r.
Lemma split_tail n b r Rt :
 tailAt n b r=den Rt 0inf -> (p4 (span3 n)<=Z.of_nat b)%Z ->
 tailAt n (paid3 n) (far3 n b r)=den Rt 0inf.
Proof.
 intros E B. rewrite <- E. unfold tailAt,lin3e197_span.behind,far3.
 rewrite <- zsplit. replace (paid3 n+(b-paid3 n)) with b by (pose proof (paid3_eq n);lia).
 reflexivity.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv zStart lin3e227_upper.zone lin3e20_zone.denZ Relay lin3e221_loop.PairInv lin3e225_contact.highLeft lin3e226_space.exitSize.
Local Opaque advance twoTurns Aligned lin3e224_guard.upperOK lin3e224_class.balanced lin3e92_inv.remT.
Local Opaque highLast lin3e229_test.passesU fits.
Local Opaque ThirdAt lin3e230_tight.funded.
Local Opaque thirdStop lin3e232_short.tooShort lin3e232_high.smallWindow.
Local Opaque swept3 span3.
Theorem paid_five L y b Rt c40 :
 reserve 1 y b Rt ->
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 ->
 exists dst,
 let st:=twoTurns 5 25 4 (placedL 5 17 2 y) in
 Aligned 5 41 8 st /\ fits 5 (balanceAt 5 41 8) st /\ swept3 1 count5 28 41 8 L st y (paid3 1) (far3 1 b beyond) dst /\ c40 -[L3]->+ dst.
Proof.
 intros Reserve I.
 destruct (two_turns 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 2
    room56 window40 (le_n _) ltac:(change (1<=34);lia) Logic.I I)
   as (_ & _ & c48 & c56 & X & Y & A & B).
 destruct (three_trails 5 3 25 4 2 (placedL 5 17 2 y) ltac:(lia) four_lifts Logic.I
   window40_long (le_n _) ltac:(change (2<=34);lia) (proj1 I) (proj1 A) (proj1 B)) as (H & F).
 destruct (train_guards 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B)) as (U & S0a & D).
 destruct (fire_loop 1 count5 28 41 8 L Rt _ c56 y 3 B F H U) as (dst & Run & T).
 destruct (at_train 5 count5 28 41 8 L Rt _ y dst 3 ltac:(lia) H S0a T)
   as (c & Walk & J).
 destruct (pass3 1 count5 28 41 8 L Rt _ y c 3 (paid3 1) (far3 1 b beyond)
    (split_tail _ _ _ _ (proj2 (proj2 Reserve)) (reserve_tail _ _ _ _ Reserve))
    (Z.eq_le_incl _ _ (eq_sym (paid3_eq 1))) H S0a D J) as (v & W & E).
 exists v. split;[exact (proj1 B)|]. split;[exact F|]. split;[exact E|].
 exact (progress_trans _ _ _ _ X (progress_trans _ _ _ _ Y
    (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Walk W)))).
Qed.
