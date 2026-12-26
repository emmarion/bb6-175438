From L3 Require lin3e505_clock lin3e514_refresh lin3ex6u_c_h17_e595_birth lin3ex6u_c_x06_base lin3h15_e525_plan lin3h16_e512_turn lin3h17_base lin3h17_e512_turn lin3h17_e514_place lin3h17_e527_four lin3h17_e528_scale lin3h17_e595_handoff lin3h17_limit lin3x03_pay lin3x03_u_e595_bills lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e514_refresh lin3e505_clock lin3h15_e525_plan lin3h16_e512_turn lin3h17_base lin3h17_limit lin3h17_e512_turn lin3h17_e514_place lin3h17_e527_four lin3h17_e528_scale lin3h17_e595_handoff.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma prefix_ordinary ka v :
 9<=ka<=ka -> loadedW ka v ->
 ordinary 11 (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)).
Proof.
 intros K L.
 assert (S0:lin3x15_pay.anyDate ka 2) by (exact I).
 assert (C:@calls true ka 4 7 (refreshed 2 v) [] (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v]).
 { exact (@append_calls true ka 4 3 4 _ _ _ _ _ _
    (@lin3ex6u_c_h17_e595_birth.priced_birth true ka 2 v ltac:(lia) S0 (origin_small ka 7 ltac:(lia) ltac:(lia)) L)
    (@three_calls true ka 4 (@refund true ka 2) [@placed true ka 2 v])). }
 destruct (@lin3x03_u_e595_bills.priced_bills true ka 4 7 (refreshed 2 v) [] _ _ ltac:(lia) (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia))
   (origin_small ka 11 ltac:(lia) ltac:(lia)) (conj eq_refl eq_refl) (@regular_bank true ka v ltac:(lia) L) C) as (_ & O & _).
 exact O.
Qed.
