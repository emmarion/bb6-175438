From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e216_room lin3e218_space lin3e221_start lin3e227_first lin3e227_five lin3e228_loop lin3e228_two lin3e234_over lin3e234_paid lin3e234_scale lin3e235_five lin3e235_resume lin3e236_back lin3e236_fresh lin3e239_restart lin3e248_forty lin3e248_resume lin3e93_sweep.
From L3 Require Import lin3e248_forty lin3e248_resume.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e228_two lin3e236_fresh lin3e236_back lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e221_start lin3e202_blank lin3e227_first lin3e227_five lin3e234_paid lin3e234_scale lin3e234_over lin3e235_resume lin3e235_five lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e202_five lin3e218_space lin3e239_restart lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third.
Local Opaque even3 keep3 lin3e236_deposit.depositSize issued stored3 freshL.
Local Opaque twoTurns lin3e229_facts.fits lin3e229_facts.highLast placedL.
Theorem interval64 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists L rs a g Rt dst, List.length rs=2 /\
 (Z.of_N a<=4*p4 (even3 1))%Z /\ (p4 (even3 1)<=4*Z.of_N (a-2))%Z /\
 ((8*p4 z<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ keep3 1 g beyond=den Rt 0inf /\
 Loop 1 count5 32 49 10 L Rt (freshL rs (N.to_nat a)) dst /\ c0 -[L3]->+ dst.
Proof.
 intros Zlo Zhi.
 destruct (interval40 z Zlo Zhi) as (L & y & b & R & c40 & Res & (Bound & Cap) & A & P).
 destruct (guards56 _ _ _ _ _ Res A) as (Pass & Short).
 destruct (paid_five _ _ _ _ _ Res A) as (c & U & F & S0a & W).
 assert (Old:(16*p4 (even3 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ Zlo). clear - H Bound. lia. }
 destruct (swept_down 1 count5 28 41 8 L _ y b beyond c Old S0a) as (v & Run & O).
 destruct (interval_resume z 1 count5 28 41 8 L _ y b beyond v 2 3 Zlo Bound
   ltac:(change (7<=56);lia) eq_refl room64 window56 U F finite_end Pass Short O)
   as (a & g & Rt & Top & Ba & (G & Smaller) & E & Len & _ & mid & dst & w & Inv & X & T & Z0).
 destruct (after_two 5 25 4 (placedL 5 17 2 y) I) as (_ & _ & _ & H & _).
 rewrite as_fresh in Len,Z0.
 exists L. eexists. exists a,g,Rt,dst. split;[exact (eq_trans Len H)|].
 split;[exact Top|]. split;[exact Ba|]. split;[exact (conj G (Nat.le_trans _ _ _ Smaller Cap))|]. split;[exact E|]. split;[exact Z0|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ W
   (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ X T)))).
Qed.
