From L3 Require lin3e227_five lin3e228_five lin3e228_loop.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e228_loop lin3e227_five lin3e228_five.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window40_long : window 5 25 4 4.
Proof. split;[exact (proj1 window40)|]. split;[lia|apply early_margin;lia]. Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e221_start.count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft lin3e226_space.exitSize.
Local Opaque lin3e228_free.advance lin3e228_free.Aligned lin3e227_relay.balanceAt.
