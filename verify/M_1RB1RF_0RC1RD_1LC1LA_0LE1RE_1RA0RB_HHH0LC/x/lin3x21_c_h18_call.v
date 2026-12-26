From L3 Require lin3e223_place lin3e288_reserve lin3e42_fast lin3h15_base lin3h16_e507_seq lin3h16_e512_range lin3h17_e512_turn lin3h17_e546_gate lin3h17_e557_band lin3x15_pay lin3x21_c_h17_e595_range.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h15_base lin3h17_e512_turn.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h16_e507_seq lin3h16_e512_range lin3h17_e546_gate lin3h17_e557_band lin3e42_fast.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3h15_e505_pay.exitPay lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_lands := (@lin3x21_c_h17_e595_range.regular_lands LINE_).
Lemma refund_rich ka d :
 7<=ka -> lin3x15_pay.anyDate ka d -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof.
 intros K S0 H. pose proof (at_four ka d ltac:(lia) H) as R.
 destruct (proj1 (regular_lands ka d K S0 R)) as [Y [W _]].
 destruct R as (_ & _ & _ & _ & [X _]).
 exact (rich_return (upperP ka) (payout ka d) (fee ka d) (regA_PL ka 1 ltac:(lia)) X W).
Qed.
End Line.
