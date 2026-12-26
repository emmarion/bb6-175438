From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e373_return lin3e371_drain lin3e366_join lin3e359_scale lin3e373_cost lin3e472_m4.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma jump_seven : Z.of_nat (jumpSize 7 (throughD 7 (depthD 7)))=7662170%Z.
Proof.
 pose proof (f_equal Z.of_nat (jump_formula 7)) as E.
 pose proof (f_equal Z.of_nat (regular_size _ _ seven_size)) as A.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in E,A. rewrite N_nat_Z in A. lia.
Qed.
