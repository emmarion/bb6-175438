From L3 Require lin3e20_zone lin3e223_place lin3e34_tr lin3e512_turn lin3e525_tick lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_clock lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e527_four lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle lin3x03_pay lin3x03_u_e595_bills lin3x03_u_h81_tick lin3x15_pay lin3x21_c_h17_e595_range lin3x21_c_h18_call.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3h15_e504_class.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_e505_clock lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h18_cycle.
Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Local Opaque due.
From L3 Require Import lin3x03_u_h81_tick.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3x21_c_h17_e595_range.regular_gate LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3x21_c_h18_call.refund_rich LINE_).
Local Notation rowReady := (@lin3h18_cycle.rowReady LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem split_rise ka D G (z':list lev) :
 7<=ka -> matureLine ka -> lin3x15_pay.anyDate ka D -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 match lastRow ka D G with
 | (m,_,Some g,_) => lvOf (upperP ka) (afterCarry (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) m) g)::z'
     =line ka (2*(D+2)) (startRow (D+2) (refund ka D)) z'
 | _ => False end /\
 bills ka (2*(D+2)) 3 (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) z') (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) z') /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K ML S0 H (F & O & B). assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h & Pay).
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 rewrite last_shape in O,B. rewrite last_shape.
 destruct (split_tick ka (2*D+3) _ _ _ _ z' K6 ML H3 O B
   ltac:(exists h,h,3;rewrite far_save;exact Pay)) as (B1 & Up).
 rewrite <-last_shape in Up,B1. rewrite restart_fields in Up,B1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in Up,B1,O1 by lia. replace (S (S D)) with (D+2) in Up,B1,O1 by lia.
 destruct (priced_bills ka (2*(D+2)) 3 _ z' _ z' K6 ML ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1
   (three_calls ka (D+2) (refund ka D) z')) as (T & O' & B').
 replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia.
 split;[cbv beta iota;replace (S (S D)) with (D+2) by lia;exact Up|]. split;[exact T|]. split;[exact (refund_rich ka D K S0 H3)|].
 replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
