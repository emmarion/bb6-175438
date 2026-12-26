From L3 Require lin3e216_room lin3e233_train lin3e366_train lin3e386_fund lin3e394_scale lin3e395_entry lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e386_fund lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e394_scale lin3e395_entry lin3e366_train lin3e233_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma six_ceiling : (ceiling6<=p4 (z3 (outgoing 2) (returnSize 2-2)))%Z.
Proof.
 unfold ceiling6. apply compare_p4. apply Nat2Z.inj_le.
 pose proof (proj2 six_sizes) as Y. unfold acrossSize,sizeD in Y.
 rewrite Nat2Z.inj_add in Y. rewrite !Nat2Z.inj_add,N_nat_Z. lia.
Qed.
Local Opaque lin3e203_ret.power p4.
