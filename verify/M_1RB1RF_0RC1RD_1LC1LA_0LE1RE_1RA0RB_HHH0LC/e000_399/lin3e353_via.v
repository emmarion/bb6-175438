From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e202_five lin3e216_room lin3e221_start lin3e227_first lin3e227_five lin3e228_loop lin3e228_two lin3e231_known lin3e234_scale lin3e235_five lin3e236_back lin3e236_deposit lin3e239_restart lin3e241_size lin3e242_supply lin3e352_early lin3e353_five lin3e353_resume lin3e93_sweep lin3e98_frz0.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e202_five lin3e241_size lin3e242_supply lin3e228_loop lin3e228_two lin3e236_deposit lin3e236_back lin3e216_room lin3e239_restart lin3e221_start lin3e202_blank lin3e227_first lin3e227_five lin3e231_known lin3e234_scale lin3e235_five lin3e98_frz0.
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
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third.
Local Opaque even3 lin3e235_resume.keep3 depositSize issued lin3e236_turns.triple stored3 lin3e236_push.after3 lin3e236_fresh.freshL.
Local Opaque lin3e236_turns.ready4 twoTurns lin3e229_facts.fits lin3e229_facts.highLast placedL.
Local Opaque lin3e238_merge.at4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4.
Local Opaque lin3e239_point.stopped4 lin3e242_down.fell4.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones.
Local Opaque lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd.
From L3 Require Import lin3e236_deposit lin3e353_resume lin3e352_early lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e353_over.preciseOver lin3e236_measure.MeasuredAt lin3e353_class.Classified Nfz.
From L3 Require Import lin3e353_five lin3e231_known lin3e93_sweep.
Local Open Scope nat_scope.
Definition At40 L src y b Rt c :=
 reserve 1 y b Rt /\ ((16*p4 (S (odd4 1))<=Z.of_nat b)%Z /\ b<=N.to_nat rear) /\
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c /\
 src -[L3]->+ c.
Theorem via64 L src y b R c40 :
 At40 L src y b R c40 ->
 exists rs a g Rt dst, At64 L src rs a g Rt dst /\
 ((Z.of_N a+Z.of_nat g-Z.of_nat (Nfz (depositSize 1))) mod 4=
  (Z.of_nat y+Z.of_nat b-1) mod 4)%Z.
Proof.
 intros (Res & (Bound & Cap) & A & P).
 set (z:=S (odd4 1)) in *.
 pose proof (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) as Zlo.
 destruct (guards56 _ _ _ _ _ Res A) as (Pass & Short).
 assert (Old:(16*p4 (even3 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ Zlo). unfold z in Bound. clear - H Bound. lia. }
 destruct (track_five L y b R c40 Res A Old) as (v & U & F & Cl & O & Run).
 destruct (classified_resume z 1 count5 28 41 8 L _ y b lin3e202_blank.beyond v 2 3 Zlo Bound
   ltac:(clear;change (7<=56);lia) eq_refl room64 window56 U F finite_end Pass Short Cl O)
   as (a & g & Rt & Top & Ba & (G & Smaller) & Cong & E & Len & _ & mid & dst & w & Inv & X & T & Z0).
 destruct (after_two 5 25 4 (placedL 5 17 2 y) I) as (_ & _ & _ & H & _).
 rewrite as_fresh in Len,Z0.
 eexists. exists a,g,Rt,dst. split;[|exact Cong]. split;[exact (eq_trans Len H)|].
 split;[exact Top|]. split;[exact Ba|]. split;[exact (conj (enough4 1 g G) (Nat.le_trans _ _ _ Smaller Cap))|].
 split;[exact E|]. split;[exact Z0|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ X T))).
Qed.
