From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e20_zone lin3e221_loop lin3e221_start lin3e223_place lin3e228_loop lin3e229_window lin3e234_scale lin3e235_resume lin3e236_deposit lin3e236_five lin3e236_fresh lin3e236_push lin3e237_five lin3e237_next lin3e238_blank lin3e238_merge lin3e239_bound lin3e239_point lin3e241_size lin3e242_down lin3e352_issue lin3e352_via lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e202_five lin3e241_size lin3e242_down lin3e20_zone lin3e223_place lin3e228_loop lin3e236_fresh lin3e236_deposit lin3e236_push lin3e239_point lin3e239_bound lin3e237_five lin3e237_next lin3e238_merge lin3e238_blank lin3e221_start lin3e221_loop lin3e202_blank lin3e229_window lin3e234_scale lin3e235_resume lin3e236_five.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third.
Local Opaque even3 keep3 depositSize lin3e236_back.issued lin3e236_turns.triple lin3e236_back.stored3 lin3e236_push.after3 freshL.
Local Opaque lin3e236_turns.ready4 lin3e228_two.twoTurns lin3e229_facts.fits lin3e229_facts.highLast.
Local Opaque at4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4.
Local Opaque stopped4 fell4.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones.
Local Opaque lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd.
From L3 Require Import lin3e236_push lin3e236_deposit lin3e352_issue lin3e352_via lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Definition At64 L src rs a g Rt dst := List.length rs=2 /\
 (Z.of_N a<=4*p4 (even3 1))%Z /\ (p4 (even3 1)<=4*Z.of_N (a-2))%Z /\
 ((32*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ keep3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 Loop 1 count5 32 49 10 L Rt (freshL rs (N.to_nat a)) dst /\ src -[L3]->+ dst.
Lemma issue_room n :
 upperP (level n)+upperP (level n)+7<=depositSize n.
Proof.
 pose proof (proj1 (deposit_scale n)) as H. unfold front3,Pnx in H. lia.
Qed.
Theorem via120 L src rs a g Rt c :
 At64 L src rs a g Rt c ->
 exists b h dst, At120 L src rs a g b h dst /\
 (Z.of_nat h mod 4=(Z.of_N a-2) mod 4)%Z.
Proof.
 intros (Len & Top & B & G & E & H & P).
 destruct (deposit_scale 1) as (D & A & _).
 destruct (push_third 1 count5 32 49 10 L Rt rs (N.to_nat a) c 2 3 (depositSize 1)
   A D (deposit_price _ _ B) four_lifts room96 window64 (le_n _) ltac:(rewrite Len;clear;lia) H)
   as (X & b & h & d & U & V & R & O & Q & J).
 pose proof (upper_issue 5 49 10 rs _ b h _ ltac:(clear;lia) R
   (issue_room 1) (deposit_price _ _ B) O) as Mod.
 pose proof (space64 rs a b h Top R O) as Y.
 assert (Len2:List.length (lin3e236_push.after3 5 49 10 rs (N.to_nat a))=4)
   by exact (eq_trans X (f_equal S (f_equal S Len))).
 destruct (next_meet 1 count5 32 49 10 L Rt rs (N.to_nat a) b h d 2 3
   ltac:(clear - Len;intro W;rewrite W in Len;discriminate) R O U four_lifts room120 window96 (le_n _)
   X ltac:(change (S (S (List.length (lin3e236_push.after3 5 49 10 rs (N.to_nat a))))<=34);rewrite Len2;clear;lia) J)
   as (_ & Sync & Eq & _ & Ready & Pass & e & T & Linked).
 pose proof (guard64 rs _ Len R) as F.
 destruct (linked_merge 5 count5 48 81 18 L Rt _ _ h _ e ltac:(clear;lia)
   (enough3 _ _ V) F Eq Linked) as (dst & Z0 & C).
 pose proof (enough3 _ _ V) as Big.
 destruct (stop4 5 count5 48 81 18 L Rt _ _ h _ dst _ ltac:(clear;lia)
   F ltac:(clear - Big;lia) Y E C) as (mid & W & St).
 destruct (fall4 1 count5 48 81 18 L _ _ h _ g lin3e202_blank.beyond mid (proj1 G) St)
   as (out & Finish & End).
 exists b,h,out. split;[|clear - Mod;lia].
 split;[exact Len|]. split;[exact Len2|]. split;[exact G|].
 split;[exact U|]. split;[exact V|]. split;[exact Y|]. split;[exact R|]. split;[exact Sync|].
 split;[exact F|]. split;[exact Ready|]. split;[exact Pass|]. split;[exact End|].
 exact (progress_trans _ _ _ _
  (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ P
   (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ T Z0))) W) Finish).
Qed.
