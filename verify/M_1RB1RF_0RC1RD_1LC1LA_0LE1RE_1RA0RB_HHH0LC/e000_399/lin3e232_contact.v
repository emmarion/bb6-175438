From L3 Require lin3e223_five lin3e224_guard lin3e227_five lin3e227_relay.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e224_guard lin3e227_relay lin3e227_five lin3e223_five.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e221_start.count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e20_zone.denZ Relay lin3e221_loop.PairInv.
Local Opaque upperOK lin3e224_class.balanced lin3e92_inv.remT.
Lemma ready17 : upperOK 5 (balanceAt 5 17 2).
Proof.
 exact (upper_guard 5 17 2 ltac:(lia)
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia))
   (early_margin 17 2 ltac:(lia) ltac:(lia)) exp17).
Qed.
Local Opaque balanceAt.
