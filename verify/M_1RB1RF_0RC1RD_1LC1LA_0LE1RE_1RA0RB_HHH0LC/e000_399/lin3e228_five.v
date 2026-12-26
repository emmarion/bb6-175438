From L3 Require lin3e137_cnt lin3e210_six lin3e221_start lin3e223_five lin3e224_class lin3e227_first lin3e227_five lin3e227_upper lin3e228_free lin3e228_loop.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e210_six lin3e137_cnt lin3e221_start lin3e224_class lin3e227_upper lin3e227_first lin3e228_free lin3e228_loop lin3e227_five lin3e223_five.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room56 : 56<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window40 : window 5 25 4 3.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|apply early_margin;lia].
Qed.
Lemma align40 y : UpInv 5 (placedL 5 17 2 y) ->
 Aligned 5 25 4 (placedL 5 17 2 y).
Proof.
 intro H. exact (align_next 5 17 2 _ ltac:(lia)
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia))
   (window_checks 5 25 4 3 ltac:(lia) window40 0 ltac:(lia)) H eq_refl).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk.
Local Opaque UpInv lin3e227_start.zStart zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft lin3e226_space.exitSize.
Local Opaque advance Aligned lin3e227_relay.balanceAt.
