From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e520_gaps lin3e525_tick lin3e558_action lin3ex6u_c_h18_call lin3ex6u_c_x03_u_h18_call lin3ex6u_c_x03_u_h18_cycle lin3ex6u_c_x06_base lin3h15_e504_class lin3h15_e504_hist lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_limit lin3h18_cycle lin3h18_touch lin3h20_cycle lin3x03_pay lin3x03_u_h20_cycle lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h15_e504_hist lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e520_gaps lin3e525_tick lin3h16_e512_turn lin3h17_e512_turn lin3h17_limit lin3h18_touch lin3h18_cycle lin3h20_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma ready_twelve ka (tok:nat) (z1 z2 z3:list lev) :
 9<=ka<=ka ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 @lin3h18_cycle.rowReady true ka 12 (@lin3h17_e512_turn.refund true ka 10).
Proof.
 intros K R1 R2 R3.
 pose proof (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia)) as ML.
 assert (S4:lin3x15_pay.anyDate ka 4) by (exact I).
 assert (S6:lin3x15_pay.anyDate ka 6) by (exact I).
 assert (S8:lin3x15_pay.anyDate ka 8) by (exact I).
 assert (S10:lin3x15_pay.anyDate ka 10) by (exact I).
 pose proof (@lin3ex6u_c_h18_call.refund_rich true ka 4 ltac:(lia) S4 (lin3h17_limit.origin_small ka (2*4+3) ltac:(lia) ltac:(lia))) as Ri.
 rewrite call_amount in R1,R2,R3.
 destruct (@lin3x03_u_h20_cycle.start_three true ka 6 _ (fresh tok) ltac:(lia) ML (lin3h17_limit.origin_small ka (2*6+3) ltac:(lia) ltac:(lia))
   ltac:(split;reflexivity) Ri) as (B0 & Y0).
 destruct (@lin3ex6u_c_x03_u_h18_cycle.cycle_rise true ka 6 _ _ z1 ltac:(lia) ML S6 (lin3h17_limit.origin_small ka (2*6+7) ltac:(lia) ltac:(lia)) Y0 R1) as (B1 & Y1).
 replace (6+2) with 8 in B1,Y1 by reflexivity.
 destruct (@lin3ex6u_c_x03_u_h18_cycle.cycle_rise true ka 8 _ _ z2 ltac:(lia) ML S8 (lin3h17_limit.origin_small ka (2*8+7) ltac:(lia) ltac:(lia)) Y1 R2) as (B2 & Y2).
 replace (8+2) with 10 in B2,Y2 by reflexivity.
 destruct (@lin3ex6u_c_x03_u_h18_cycle.cycle_rise true ka 10 _ _ z3 ltac:(lia) ML S10 (lin3h17_limit.origin_small ka (2*10+7) ltac:(lia) ltac:(lia)) Y2 R3) as (_ & Y3).
 exact Y3.
Qed.
Lemma first_full ka : 9<=ka<=ka ->
 @lin3h18_cycle.rowReady true ka 12 (@lin3h17_e512_turn.refund true ka 10) ->
 exists h, lin3e558_action.fullRow (lin3e255_tick.root ka h h 3) (@lin3h15_e504_hist.due true ka 27) (@lin3h15_e504_class.writes true ka 27 14)
   (@lin3h16_e507_seq.fee true ka 12) (@lin3h16_e512_turn.far true ka 12 (@lin3h17_e512_turn.refund true ka 10)).
Proof.
 intros K (Ri & Or & _).
 assert (S12:lin3x15_pay.anyDate ka 12) by (exact I).
 exact (@lin3ex6u_c_x03_u_h18_call.call_row true ka 12 _ ltac:(lia) S12 (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia))
   (lin3h17_limit.origin_small ka (2*12+3) ltac:(lia) ltac:(lia)) Ri Or).
Qed.
