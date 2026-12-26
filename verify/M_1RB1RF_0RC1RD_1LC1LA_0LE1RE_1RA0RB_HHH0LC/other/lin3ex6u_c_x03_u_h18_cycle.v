From L3 Require lin3e20_zone lin3e223_place lin3e525_tick lin3ex6u_c_h17_e595_range lin3ex6u_c_h18_call lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e527_four lin3h17_e528_scale lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle lin3x03_pay lin3x03_u_e595_bills lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h15_base lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3h17_e528_scale lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_e505_pay lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h18_cycle.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3ex6u_c_h17_e595_range.regular_gate LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation append_calls := (@lin3h17_e528_scale.append_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3ex6u_c_h18_call.refund_rich LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem cycle_rise ka D G z z' :
 7<=ka -> matureLine ka -> lin3x15_pay.anyDate ka D -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 Rise (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) z z' ->
 bills ka (2*D+3) 4 (line ka (2*D+3) (lastRow ka D G) z) (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) z') /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K ML S0 H (F & O & B) R. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (C:calls ka (2*D+3) 4 (lastRow ka D G) z (lastRow ka (D+2) (refund ka D)) z').
 { change 4 with (S 3). cbn [calls]. exists z'. split.
   - rewrite last_shape. split;[|exact R].
     destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h & Pay).
     exists h,h,3. rewrite far_save. exact Pay.
   - rewrite restart_fields. replace (S (2*D+3)) with (2*(D+2)) by lia. replace (S (S D)) with (D+2) by lia.
     exact (three_calls ka (D+2) (refund ka D) z'). }
 destruct (priced_bills ka (2*D+3) 4 _ z _ z' K6 ML ltac:(replace (2*D+3+4) with (2*D+7) by lia;exact H) O B C) as (T & O' & B').
 replace (2*D+3+4) with (2*D+7) in T,O',B' by lia.
 split;[exact T|]. split;[exact (refund_rich ka D K S0 H3)|].
 replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
