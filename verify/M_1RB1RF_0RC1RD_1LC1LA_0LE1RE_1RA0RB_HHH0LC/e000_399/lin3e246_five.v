From L3 Require lin3e20_zone lin3e224_class lin3e228_loop lin3e238_cross lin3e241_size lin3e243_range lin3e245_fire.
From L3 Require Import lin3e20_zone lin3e228_loop lin3e238_cross lin3e241_size.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e245_fire.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e243_range lin3e224_class.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window128_long : lin3e228_loop.window 5 113 26 17.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma child_size5 : N.of_nat (fourthSize 5)=1004713%N.
Proof.
 pose proof (proj1 (proj2 size961)) as Q. unfold even4 in Q.
 unfold fourthSize,Pnx. lia.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 even4 lin3e221_start.count5 odd4 lin3e243_place.pre3 lin3e243_place.post3.
Local Opaque fourthSize.
