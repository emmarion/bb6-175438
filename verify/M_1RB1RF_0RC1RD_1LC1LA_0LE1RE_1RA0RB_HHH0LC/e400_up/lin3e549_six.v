From L3 Require lin3e39_inst lin3e549_normal.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_normal.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e504_hist.due lin3e227_relay.balanceAt lam3 regularPrice.
Local Transparent regularPrice.
Lemma price_shift ka u t :
 regularPrice ka (u+t)=lam3^Z.of_nat t*regularPrice ka u.
Proof.
 unfold regularPrice. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
