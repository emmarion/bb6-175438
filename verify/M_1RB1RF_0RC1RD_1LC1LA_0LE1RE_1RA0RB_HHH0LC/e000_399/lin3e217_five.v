From L3 Require lin3e201_apply lin3e202_five lin3e203_parent lin3e216_five lin3e217_train.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e203_parent lin3e201_apply lin3e202_five lin3e216_five lin3e217_train.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT.
Theorem both_size : sizeV (t0 1)+S (height 5)=82417.
Proof.
 pose proof (proj1 (proj2 (older_sizes 1))) as H.
 rewrite lin3e202_five.five_t in H.
 change (sizeV (t0 1)+S (height 5)=82417).
 rewrite lin3e202_five.five_t.
 change (sizeV 3922+S (height 5)=21*3922+55) in H.
 rewrite H. vm_compute. reflexivity.
Qed.
