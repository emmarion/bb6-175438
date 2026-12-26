From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition turns d := 2^(d-3).
Lemma double_turns d : 3<=d -> turns (S d)=turns d+turns d.
Proof. intro H. unfold turns. replace (S d-3) with (S (d-3)) by lia. rewrite Nat.pow_succ_r by lia. lia. Qed.
