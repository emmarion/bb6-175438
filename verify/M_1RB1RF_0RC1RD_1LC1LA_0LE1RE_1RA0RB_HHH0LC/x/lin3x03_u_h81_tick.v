From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e257_div lin3e257_gate lin3e259_index lin3e34_tr lin3e38_fin lin3e505_clock lin3e512_turn lin3e525_tick lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_clock lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e527_four lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h17_e595_range lin3h18_call lin3h18_cycle lin3x03_pay lin3x03_u_e546_all lin3x03_u_e595_bills.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_div lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e259_index lin3e38_fin lin3e223_place lin3e20_zone lin3e505_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid token lin3e505_pay.exitPay outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e20_zone lin3e505_clock lin3e255_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3h15_e504_class.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e257_gate lin3e259_index lin3e38_fin lin3h15_e505_pay lin3h15_e505_clock lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h17_e595_range lin3h18_call.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h18_cycle.
Local Open Scope nat_scope.
Local Opaque exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation rowReady := (@lin3h18_cycle.rowReady LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem split_tick ka Q m G g gf (z':list lev) :
 6<=ka -> matureLine ka -> rootLimit ka Q -> ordinary Q (m,G,Some g,Some gf) -> fundsAt ka Q (m,G,Some g,Some gf) ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 fundsAt ka (S Q) (advance ka Q (m,G,Some g,Some gf)) /\
 lvOf (upperP ka) (afterCarry (upperP ka) (due ka Q) (writes ka Q m) g)::z'=line ka (S Q) (advance ka Q (m,G,Some g,Some gf)) z'.
Proof.
 intros K ML H O B (i & j & k & Pay).
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K ML H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as D. fold (upperP ka) in D.
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B);subst G.
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 unfold afterCarry. rewrite Y. unfold rs. unfold line. rewrite drop_row by assumption. reflexivity.
Qed.
Theorem split_rise ka D G (z':list lev) :
 7<=ka -> matureLine ka -> ka+7<=spanT D -> rootLimit ka (2*D+7) -> rowReady ka D G ->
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
