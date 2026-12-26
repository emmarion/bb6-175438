From L3 Require lin3ex6u_c_h17_e595_range lin3x03_pay lin3x03_u_e546_all lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h16_e512_turn lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e558_action lin3h15_e505_pay lin3h16_e507_seq lin3h16_e513_gap lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3e255_tick lin3e525_pass lin3e503_direct lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e259_index lin3e38_fin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation actual_range := (@lin3h17_e557_band.actual_range LINE_).
Local Notation regular_lands := (@lin3ex6u_c_h17_e595_range.regular_lands LINE_).
Local Notation regular_gate := (@lin3ex6u_c_h17_e595_range.regular_gate LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Local Opaque L3.lin3e257_exit.exitR L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma call_row ka d G :
 7<=ka -> lin3x15_pay.anyDate ka d -> matureLine ka -> rootLimit ka (2*d+3) -> rich (upperP ka) G ->
 ordinary (2*d+3) (lastRow ka d G) ->
 exists h, fullRow (root ka h h 3) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d))) (fee ka d) (far ka d G).
Proof.
 intros K S0 ML H F O. assert (K6:6<=ka) by lia.
 rewrite last_shape in O.
 pose proof (old_enough _ _ O) as M. change (S (S d)<=2*d+3) in M.
 pose proof (proj1 (limit_iff _ _ K6) H) as H'.
 pose proof (proj2 O) as X. change (S (S d)=markerAt 2 (2*d+3)) in X. rewrite <-X in H'.
 destruct (all_dates _ _ _ _ _ _ K6 ML H' O) as [L Fm].
 destruct (regular_gate ka d G K S0 (at_four ka d K6 H) F) as (Fee & h & Pay).
 exists h.
 assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (Y:lastPaid (upperP ka) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d)))=exitPay ka (2*d+3) (S (S d)))
   by exact (last_out _ _ _ K6 M).
 split;[|split;[exact Fee|]].
 - split;[|split].
   + exact (conj (root_ok ka h h 3 ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))).
   + change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d))))).
     rewrite Y. exact Fm.
   + change (dP (root ka h h 3)) with (upperP ka). rewrite Y. unfold writes. rewrite map_length,seq_length.
     Local Transparent exitPay. unfold exitPay,outR. reflexivity. Local Opaque exitPay.
 - change (dP (root ka h h 3)) with (upperP ka). rewrite Y,far_save. exact Pay.
Qed.
Local Transparent L3.lin3e257_exit.exitR L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
End Line.
