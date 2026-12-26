From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e255_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma chunks_at_depth d : 3<=d -> 8*turns d=2^d.
Proof. intro H. unfold turns. change 8 with (2^3). rewrite <-Nat.pow_add_r. f_equal. lia. Qed.
