From L3 Require lin3e0_fastphi lin3e20_zone lin3e223_place lin3e255_tick lin3e257_budget lin3e257_div lin3e257_gate lin3e259_index lin3e34_tr lin3e38_fin lin3e41_tow lin3e505_clock lin3e512_turn lin3e525_pass lin3e525_tick lin3e526_scan lin3e583_call lin3h12_route lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_clock lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e527_four lin3h17_e546_all lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h17_e595_bills lin3h17_e595_range lin3h18_call lin3h18_cycle lin3h50_lift.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_div lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e255_tick lin3e259_index lin3e38_fin lin3e223_place lin3e20_zone lin3e505_clock lin3e526_scan.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent outR.
From L3 Require Import lin3e525_pass.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e525_pass lin3e255_tick lin3h15_e504_class lin3h17_e546_all.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h12_route lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e511_scale lin3h16_e512_turn lin3h17_e595_bills lin3h17_e512_turn lin3h17_e527_four lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e257_gate lin3e259_index lin3e38_fin lin3h15_e505_pay lin3h15_e505_clock lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h17_e595_range lin3h18_call lin3h18_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Section Line.
Context {LINE_ : Line}.
Local Lemma outR_ext d e r n : dlam d=dlam e -> dkap d=dkap e -> lin3e257_gate.outR d r n=lin3e257_gate.outR e r n.
Proof. intros A B. unfold lin3e257_gate.outR. rewrite A,B. reflexivity. Qed.
Lemma root_outD ka Q i j k m :
 exitPay ka Q m=lin3e257_gate.outR (root ka i j k) (due ka Q) m.
Proof. unfold exitPay. apply outR_ext; reflexivity. Qed.
End Line.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3h17_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3h17_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Theorem route_tick ka Q m G g gf a p y z b e h w :
 let v:fields:=(m,G,Some g,Some gf) in
 6<=ka -> matureLine ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 routeAtD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) a p y z b e h w ->
 fundsAt ka (S Q) (advance ka Q v) /\
 routeAtD (upperP ka) (due ka Q) a p y (line ka Q v z) b e h (line ka (S Q) (advance ka Q v) w).
Proof.
 intros v K ML H O B (i & j & k & Pay) A. unfold v in *. clear v.
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K ML H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (W:budgeted (root ka i j k) (due ka Q) (writes ka Q m))
   by exact (conj (root_ok ka i j k ltac:(lia)) (conj P4 (lower_tested _ _ _ _ _ P4 L))).
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B). subst G.
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 assert (Len:length rs=m) by (unfold rs,writes;rewrite map_length,seq_length;reflexivity).
 rewrite <-Y in F,Pay,A.
 assert (S1:scanned (root ka i j k) (due ka Q) rs).
 { split;[exact W|]. split;[exact F|].
   change (dP (root ka i j k)) with (upperP ka). rewrite Len,Y. exact (root_outD ka Q i j k m). }
 pose proof (lin3h50_lift.transfer_routeD (root ka i j k) (due ka Q) rs g gf a p y z b e h w S1 B
   (lin3e583_call.prior_pay _ _ _ _ Pay) A) as R.
 change (dP (root ka i j k)) with (upperP ka) in R.
 unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
 exact R.
Qed.
Lemma bills_routeD ka q : forall Q z w a s g,
 bills ka Q q z w ->
 routeActionsD (upperP ka) (due ka) Q q a s g z a s g w.
Proof.
 induction q as [|q IH];intros Q z w a s g B.
 - cbn in B. subst w. repeat split.
 - destruct B as (t & R & B). exists a,s,g,t. rewrite amount_at.
   split;[apply ascendD;exact (rise_sound _ _ _ _ R)|exact (IH _ _ _ _ _ _ B)].
Qed.
Theorem root_liftD ka D G a p y z b e h w :
 7<=ka -> matureLine ka -> ka+7<=spanT D -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 routeAtD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p y z b e h w ->
 routeActionsD (upperP ka) (due ka) (2*D+3) 4 a p y (line ka (2*D+3) (lastRow ka D G) z)
   b e h (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) w) /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K ML S0 H (F & O & B) R. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (H4:rootLimit ka (2*D+4)) by exact (prior_limit ka (2*D+4) (2*D+7) K6 ltac:(lia) H).
 destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 revert O B O1. rewrite last_shape. intros O B O1.
 destruct (route_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) a p y z b e h w K6 ML H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay))) R) as (B1 & T1).
 assert (RF:advance ka (2*D+3) (S (S D),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka D),Some (far ka D G))=
   startRow (D+2) (refund ka D)).
 { rewrite <-last_shape,restart_fields. replace (D+2) with (S (S D)) by lia. reflexivity. }
 rewrite RF in B1,T1,O1.
 pose proof (three_calls ka (D+2) (refund ka D) w) as C.
 replace (S (2*D+3)) with (2*(D+2)) in B1,T1,O1 by lia.
 destruct (priced_bills ka (2*(D+2)) 3 _ w _ w K6 ML ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1 C) as (T & O' & B').
 replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia.
 split.
 - exists b,e,h,(line ka (2*(D+2)) (startRow (D+2) (refund ka D)) w). split;[exact T1|].
   replace (S (2*D+3)) with (2*(D+2)) by lia. exact (bills_routeD ka 3 _ _ _ b e h T).
 - split;[exact (refund_rich ka D K S0 H3)|].
   replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
