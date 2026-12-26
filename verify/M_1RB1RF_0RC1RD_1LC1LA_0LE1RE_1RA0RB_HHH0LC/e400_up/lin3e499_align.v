From L3 Require lin3e227_relay lin3e228_capacity lin3e27_geo lin3e38_k2 lin3e497_norm lin3e92_inv.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e92_inv lin3e227_relay lin3e228_capacity lin3e38_k2 lin3e27_geo lin3e497_norm.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem row_value ka i t :
 6<=ka -> expOK i (2+t) ->
 balanceAt ka (i+8) (S (S t))=(lam2*balanceAt ka i t+kap2K ka)%Z.
Proof.
 intros K E. unfold balanceAt. rewrite (shift_direct ka i t ltac:(lia) E). apply affine_next.
Qed.
Local Opaque lin3e224_class.balanced remT vL.
