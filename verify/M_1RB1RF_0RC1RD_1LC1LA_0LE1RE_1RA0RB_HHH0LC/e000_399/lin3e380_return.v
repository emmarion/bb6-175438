From L3 Require lin3e203_ret.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e203_ret.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma power_nonnegative n : (0<=power n)%Z.
Proof. unfold power. apply Z.pow_nonneg;lia. Qed.
Local Opaque lin3e93_sweep.p4.
