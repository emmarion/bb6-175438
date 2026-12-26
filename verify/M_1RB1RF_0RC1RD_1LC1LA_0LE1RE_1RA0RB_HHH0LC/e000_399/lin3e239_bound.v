From L3 Require lin3e223_place lin3e234_scale lin3e236_back lin3e236_turns lin3e238_cross lin3e239_band lin3e239_space lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e236_turns lin3e236_back.
Import ListNotations.
From L3 Require Import lin3e239_space lin3e239_band lin3e238_cross lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third.
Local Opaque even3 lin3e236_deposit.depositSize issued triple stored3 lin3e236_push.after3 lin3e236_fresh.freshL.
Local Opaque ready4 lin3e228_two.twoTurns lin3e229_facts.fits lin3e229_facts.highLast.
Local Opaque lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 even4.
Lemma space64 rs a b h : (Z.of_N a<=4*p4 (even3 1))%Z ->
 ready4 5 49 10 rs (N.to_nat a) ->
 issued 5 73 16 (triple 5 49 10 rs (N.to_nat a)) b h ->
 (2*Z.of_nat h<=p4 (even4 5))%Z.
Proof.
 intros H A B.
 pose proof (issued_upper 5 49 10 rs _ b h ltac:(clear;lia) A B) as G.
 apply (fourth_space 1). change (Z.of_nat h<=4*p4 (even3 1)+32*p4 (upperP 5))%Z.
 clear - G H. lia.
Qed.
