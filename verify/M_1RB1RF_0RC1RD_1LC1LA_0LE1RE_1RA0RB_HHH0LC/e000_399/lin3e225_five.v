From BusyCoq Require Individual62.
From L3 Require lin3e218_pair lin3e218_return lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e218_pair lin3e218_return lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition backGap n a v g h := residue0 (depth n) (outputV n a v g) h.
Lemma far_funds n nn a v g h : ready_pair n nn a v g h ->
 (196*p4 (depth n)<=Z.of_nat (backGap n a v g h))%Z.
Proof.
 intro H. destruct (pair_return n nn a v 0inf g h 0inf H)
   as (rho & k & _ & (R & _) & _). exact R.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK depth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e92_inv.remT.
