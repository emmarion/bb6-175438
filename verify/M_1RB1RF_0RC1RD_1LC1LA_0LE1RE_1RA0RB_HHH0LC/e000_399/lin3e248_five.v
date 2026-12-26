From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e221_start lin3e229_window lin3e233_train lin3e241_size lin3e243_range lin3e245_fire lin3e245_window lin3e246_five lin3e246_stop lin3e247_contact lin3e247_train lin3e248_bounded lin3e248_guard lin3e93_sweep.
From L3 Require Import lin3e247_train lin3e246_five lin3e247_contact lin3e248_guard lin3e248_bounded lin3e241_size.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e233_train lin3e245_fire lin3e245_window.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e229_window lin3e243_range lin3e246_stop lin3e221_start lin3e202_blank lin3e93_sweep.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones.
Local Opaque fourthSize FourthState lin3e246_phase.stoppedOdd.
Theorem level_five_train248 :
 exists L r y g dst,
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 (2*p4 (span4 1)<=Z.of_nat g<=p4 (z3 (fourthSize 5) (span4 1)))%Z /\
 FourthState 5 count5 112 209 50 12 L r y 3
   (edge5 (fourthSize 5) (span4 1) g beyond dst) /\
 c0 -[L3]->+ dst.
Proof.
 destruct interval128 as (L & r & y & g & Rt & c & F & Y & (G & Cap) & E & Start & P).
 destruct (climb_contact 1 count5 64 113 26 6 L Rt r 32 y c 2 3 3 four_lifts front_lifts
    (Nat.le_trans 248 256 count5 ltac:(clear;lia) room256)
    window128_long (le_n _) ltac:(clear;lia) ltac:(clear;lia) F Y Start) as (dst & Run & T).
 rewrite <- E in T.
 pose proof (fifth_space g G Cap) as Gap.
 destruct (train_contact 1 count5 112 209 50 12 L r y 3 g beyond dst Gap T) as (end5 & S5 & Final).
 exists L,r,y,g,end5. split;[exact F|]. split;[exact Y|]. split;[exact Gap|].
 exact (conj Final (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ P Run) S5)).
Qed.
