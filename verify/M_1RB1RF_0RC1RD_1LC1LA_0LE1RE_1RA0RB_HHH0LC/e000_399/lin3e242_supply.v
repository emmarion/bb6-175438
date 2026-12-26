From L3 Require lin3z07_g1r.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e241_size lin3e218_space lin3e202_five lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma deep_room : ample (S (odd4 1)) (N.to_nat rear).
Proof.
 eapply binary_room;[|exact (proj1 (N.leb_le _ _) lin3z07_g1r.double_rear)].
 rewrite Nat2N.inj_succ,(proj2 (proj2 size961)). vm_compute. discriminate.
Qed.
Lemma enough4 n g :
 (8*p4 (S (odd4 n))<=Z.of_nat g)%Z -> (32*p4 (odd4 n)<=Z.of_nat g)%Z.
Proof. rewrite fourS. lia. Qed.
