From L3 Require lin3e0_fastphi lin3e20_zone lin3e223_place lin3e505_clock lin3e512_turn lin3e525_tick lin3ex6u_c_h17_e595_range lin3ex6u_c_h18_call lin3h12_route lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_clock lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e527_four lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle lin3h52_root lin3i32_tok lin3x03_pay lin3x03_u_e546_all lin3x03_u_e595_bills lin3x03_u_i32_root lin3x15_pay.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone lin3e505_clock.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h12_route lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_e505_pay lin3h15_e505_clock lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h18_cycle lin3h52_root lin3i32_tok.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque exitPay.
Local Opaque due.
From L3 Require Import lin3x03_u_i32_root.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3ex6u_c_h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3ex6u_c_h18_call.refund_rich LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation root_outD := (@lin3h52_root.root_outD LINE_).
Local Notation bills_routeD := (@lin3h52_root.bills_routeD LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem tok_root ka D G jc z wf :
 7<=ka -> matureLine ka -> lin3x15_pay.anyDate ka D -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 exitTok (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) jc z wf ->
 exitTok (upperP ka) (due ka (2*D+3)) jc (line ka (2*D+3) (lastRow ka D G) z)
   (fun a=>line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf a)) /\
 (forall x (b:bool) (s g:nat), routeActionsD (upperP ka) (due ka) (2*(D+2)) 3 b s g
    (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf x)) b s g
    (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) (wf x))) /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K ML S0 H (F & O & B) R. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (H4:rootLimit ka (2*D+4)) by exact (prior_limit ka (2*D+4) (2*D+7) K6 ltac:(lia) H).
 destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 revert O B O1. rewrite last_shape. intros O B O1.
 destruct (tok_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) jc z wf K6 ML H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay))) R) as (B1 & T1).
 assert (RF:advance ka (2*D+3) (S (S D),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka D),Some (far ka D G))=
   startRow (D+2) (refund ka D)).
 { rewrite <-last_shape,restart_fields. replace (D+2) with (S (S D)) by lia. reflexivity. }
 rewrite RF in B1,T1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in B1,T1,O1 by lia.
 assert (Bl:forall x, exists T:bills ka (2*(D+2)) 3 (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf x))
      (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) (wf x)),
    ordinary (2*D+7) (lastRow ka (D+2) (refund ka D)) /\ fundsAt ka (2*D+7) (lastRow ka (D+2) (refund ka D))).
 { intro x. pose proof (three_calls ka (D+2) (refund ka D) (wf x)) as C.
   destruct (priced_bills ka (2*(D+2)) 3 _ (wf x) _ (wf x) K6 ML
     ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1 C) as (T & O' & B').
   replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia. exists T. exact (conj O' B'). }
 split;[exact T1|]. split.
 - intros x b s g. destruct (Bl x) as (T & _). exact (bills_routeD ka 3 _ _ _ b s g T).
 - destruct (Bl 0%N) as (_ & O' & B').
   split;[exact (refund_rich ka D K S0 H3)|].
   replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
