From L3 Require lin3e20_zone lin3e223_place lin3e525_tick lin3ex6u_c_h17_e595_range lin3ex6u_c_x03_u_h52_chain lin3h12_route lin3h15_base lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle lin3h52_chain lin3h52_root lin3h56_fact lin3x03_pay lin3x03_u_e546_all lin3x03_u_h56_root lin3x15_pay.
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
From L3 Require Import lin3e223_place lin3e20_zone.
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
From L3 Require Import lin3e223_place lin3h12_route lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_e505_pay lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h18_cycle lin3h52_root lin3h52_chain lin3h56_fact.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque exitPay.
Local Opaque due.
From L3 Require Import lin3x03_u_h56_root.
Section Line.
Context {LINE_ : Line}.
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3ex6u_c_h17_e595_range.regular_gate LINE_).
Local Notation root_outD := (@lin3h52_root.root_outD LINE_).
Local Notation root_chainD := (@lin3ex6u_c_x03_u_h52_chain.root_chainD LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma fact_lift ka D G c a p z :
 7<=ka -> matureLine ka -> lin3x15_pay.anyDate ka D -> rootLimit ka (2*D+3) -> rowReady ka D G ->
 stateFact c (upperP ka) (due ka (2*D+3)) a p (line ka (2*D+3) (lastRow ka D G) z) ->
 stateFact c (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p z.
Proof.
 intros K ML S0 H3 (F & O & B). assert (K6:6<=ka) by lia.
 destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 revert O B. rewrite last_shape. intros O B.
 exact (fact_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) c a p z K6 ML H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay)))).
Qed.
Theorem cover_rootD ka c N M D u (fn:nat->Z) a p y z :
 7<=ka -> matureLine ka -> 2<=D -> (forall k, k<=M -> lin3x15_pay.anyDate ka (D+2*k)) ->
 rootLimit ka (2*(D+2*M)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall k, k<=M -> fn (u+k)=amtD ka (D+2*k)) -> 2*D+3+4*M<N ->
 coveredD c (upperP ka) (due ka) N (2*D+3) a p y (rowD ka D z) ->
 coveredD c (Pnx (upperP ka)) fn (u+M) u a p y z.
Proof.
 intros K ML D2 Sp H Y E HN C q a1 j g t L U. assert (K6:6<=ka) by lia.
 destruct (root_chainD ka q D u fn a p y z a1 j g t K ML D2 (fun k Hk=>Sp k ltac:(lia))
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y (fun k Hk=>E k ltac:(lia)) U) as (A & Y2).
 pose proof (C (4*q) a1 j g _ ltac:(lia) A) as Z0.
 rewrite (E q ltac:(lia)),amtD_eq.
 apply (fact_lift ka (D+2*q) (refund ka (D+2*q-2)) c a1 j t K ML (Sp q ltac:(lia))
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y2).
 rewrite rowD_eq in Z0. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Z0 by lia. exact Z0.
Qed.
End Line.
