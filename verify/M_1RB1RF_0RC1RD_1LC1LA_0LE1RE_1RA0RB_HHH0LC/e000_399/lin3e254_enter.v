From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_class.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e228_loop lin3e243_range lin3e253_transfer lin3e253_link lin3e254_series lin3e254_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_start n N k i t m l Rt r h u xs a v H g c :
 1<=H -> series4 (level n) v H ->
 Linked4 n N k i t m l Rt r h u xs a (update4 (level n) v) (frozen4 (level n) v g) c ->
 Stack4 n N k i t m l Rt r h u xs a v H 1 (frozen4 (level n) v g) c.
Proof.
 intros D F J. split;[exact F|]. split;[|exact J].
 split;[exact (proj1 (proj2 (proj2 (proj2 J))))|].
 rewrite (proj1 (frozen_shape _ _ _)). exact (proj1 (F 1 D)).
Qed.
Lemma window512 : window 5 497 122 18.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
