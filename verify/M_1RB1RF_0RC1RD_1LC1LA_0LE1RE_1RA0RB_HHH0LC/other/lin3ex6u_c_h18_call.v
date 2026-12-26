From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e259_index lin3e288_class lin3e288_reserve lin3e38_fin lin3e42_fast lin3e521_scale lin3e536_flow lin3e560_gap lin3ex6u_c_h17_e595_range lin3h15_base lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_range lin3h16_e512_turn lin3h16_e513_gap lin3h17_e512_turn lin3h17_e513_gap lin3h17_e515_fund lin3h17_e546_all lin3h17_e546_gate lin3h17_e557_band lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e560_gap lin3h15_base lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e536_flow lin3e521_scale lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_range lin3h16_e513_gap lin3h17_e513_gap lin3h17_e515_fund lin3h17_e546_all lin3h17_e546_gate lin3h17_e557_band lin3e42_fast lin3e255_tick lin3e288_class lin3e259_index lin3e38_fin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque exitPay lin3h15_e504_hist.due.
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
Local Notation all_dates := (@lin3h17_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Lemma refund_rich ka d :
 7<=ka -> lin3x15_pay.anyDate ka d -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof.
 intros K S0 H. pose proof (at_four ka d ltac:(lia) H) as R.
 destruct (proj1 (regular_lands ka d K S0 R)) as [Y [W _]].
 destruct R as (_ & _ & _ & _ & [X _]).
 exact (rich_return (upperP ka) (payout ka d) (fee ka d) (regA_PL ka 1 ltac:(lia)) X W).
Qed.
Lemma short_rest ka d z v :
 7<=ka -> lin3x15_pay.anyDate ka d -> rootLimit ka (2*d+3) ->
 spacing (Pnx (upperP ka)) z -> S (Pnx (upperP ka))+2<=z -> strongPrice z v ->
 narrowSeed (Pnx (upperP ka)) (rest ka d v).
Proof.
 intros K S0 H Sp Lz P. assert (K6:6<=ka) by lia.
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d K S0 R)) as [Y [W _]].
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 pose proof (actual_range ka (2*d) d (2*d+3) K6 ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A B].
 pose proof (actual_range ka (2*d+1) (S d) (2*d+3) K6 ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [A' B'].
 unfold rest,saved. rewrite lock_value.
 exact (proj2 (narrow_return (upperP ka) z v _ _ _ _
    (regA_PL ka 1 ltac:(lia)) Sp Lz P A ltac:(lia) A' ltac:(lia) Y W)).
Qed.
End Line.
