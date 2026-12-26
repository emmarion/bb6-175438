From L3 Require lin3x03_u_h18_cycle lin3x03_u_h20_cycle lin3x06_base.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e227_relay lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e520_gaps lin3e525_tick lin3h13_zone lin3h15_e525_depth lin3h16_e511_scale lin3h17_e512_turn lin3h17_limit lin3h17_prefix lin3h18_call lin3h18_touch lin3h18_twelve.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
From L3 Require Import lin3h20_cycle.
Lemma twentyseven_bills ka (tok:nat) (z1 z2 z3:list lev) :
 9<=ka<=26 ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 @bills true ka 12 3 (twelveZone ka tok) (rowAt ka 6 (fresh tok)) /\
 @bills true ka 15 4 (rowAt ka 6 (fresh tok)) (rowAt ka 8 z1) /\
 @bills true ka 19 4 (rowAt ka 8 z1) (rowAt ka 10 z2) /\
 @bills true ka 23 4 (rowAt ka 10 z2) (rowAt ka 12 z3).
Proof.
 intros K R1 R2 R3.
 pose proof (lin3x06_base.mature_origin ka ltac:(lia)) as ML.
 assert (S4:ka+7<=@lin3h16_e511_scale.spanT true 4) by (change (@lin3h16_e511_scale.spanT true 4) with 50;lia).
 assert (S6:ka+7<=@lin3h16_e511_scale.spanT true 6) by (change (@lin3h16_e511_scale.spanT true 6) with 66;lia).
 assert (S8:ka+7<=@lin3h16_e511_scale.spanT true 8) by (change (@lin3h16_e511_scale.spanT true 8) with 82;lia).
 assert (S10:ka+7<=@lin3h16_e511_scale.spanT true 10) by (change (@lin3h16_e511_scale.spanT true 10) with 98;lia).
 pose proof (@refund_rich true ka 4 ltac:(lia) S4 (origin_small ka (2*4+3) ltac:(lia) ltac:(lia))) as Ri.
 rewrite call_amount in R1,R2,R3.
 destruct (@lin3x03_u_h20_cycle.start_three true ka 6 _ (fresh tok) ltac:(lia) ML (origin_small ka (2*6+3) ltac:(lia) ltac:(lia))
   ltac:(split;reflexivity) Ri) as (B0 & Y0).
 destruct (@lin3x03_u_h18_cycle.cycle_rise true ka 6 _ _ z1 ltac:(lia) ML S6 (origin_small ka (2*6+7) ltac:(lia) ltac:(lia)) Y0 R1) as (B1 & Y1).
 replace (6+2) with 8 in B1,Y1 by reflexivity.
 destruct (@lin3x03_u_h18_cycle.cycle_rise true ka 8 _ _ z2 ltac:(lia) ML S8 (origin_small ka (2*8+7) ltac:(lia) ltac:(lia)) Y1 R2) as (B2 & Y2).
 replace (8+2) with 10 in B2,Y2 by reflexivity.
 destruct (@lin3x03_u_h18_cycle.cycle_rise true ka 10 _ _ z3 ltac:(lia) ML S10 (origin_small ka (2*10+7) ltac:(lia) ltac:(lia)) Y2 R3) as (B3 & _).
 replace (10+2) with 12 in B3 by reflexivity.
 replace (2*6) with 12 in B0 by reflexivity. replace (2*6+3) with 15 in B0,B1 by reflexivity.
 replace (2*6+7) with 19 in B1 by reflexivity. replace (2*8+3) with 19 in B2 by reflexivity.
 replace (2*8+7) with 23 in B2 by reflexivity. replace (2*10+3) with 23 in B3 by reflexivity.
 replace (2*10+7) with 27 in B3 by reflexivity.
 unfold twelveZone,rowAt.
 replace (6-2) with 4 by reflexivity. replace (8-2) with 6 by reflexivity.
 replace (10-2) with 8 by reflexivity. replace (12-2) with 10 by reflexivity.
 replace (2*6+3) with 15 by reflexivity. replace (2*8+3) with 19 by reflexivity.
 replace (2*10+3) with 23 by reflexivity. replace (2*12+3) with 27 by reflexivity.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Theorem twentyseven_tests ka (tok:nat) (z1 z2 z3:list lev) (a:bool) (s g:nat) :
 9<=ka<=26 ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 testActionsD (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) 12 15 a s g (twelveZone ka tok) a s g (rowAt ka 12 z3).
Proof.
 intros K R1 R2 R3. destruct (twentyseven_bills ka tok z1 z2 z3 K R1 R2 R3) as (B0 & B1 & B2 & B3).
 pose proof (bills_testsF ka 3 12 _ _ a s g B0) as T0.
 pose proof (bills_testsF ka 4 15 _ _ a s g B1) as T1.
 pose proof (bills_testsF ka 4 19 _ _ a s g B2) as T2.
 pose proof (bills_testsF ka 4 23 _ _ a s g B3) as T3.
 pose proof (tests_join _ _ 3 4 12 15 7 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl T0 T1) as U1.
 pose proof (tests_join _ _ 7 4 12 19 11 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl U1 T2) as U2.
 exact (tests_join _ _ 11 4 12 23 15 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl U2 T3).
Qed.
