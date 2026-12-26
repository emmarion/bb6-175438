From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_count lin3e240_train lin3e214_end lin3e240_finish lin3e249_train lin3e249_guard lin3e126_foldz lin3e133_foldv lin3e133_vlife lin3e249_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition endV5 z J := -8*J-16+32*p4 z.
Definition out5 z J g : sst := (KE,[],(2+z)%nat,endV5 z J-Z.of_nat g).
Lemma end5_guard z J g : (10<=z)%nat ->
 bres J=2%nat -> p4 z<=32*J -> 2*J<=7*p4 z -> p4 z<=Z.of_nat g ->
 vendV (phase4 z J) (N.of_nat g)=Some (out5 z J g).
Proof.
 intros Z0 B L U G.
 pose proof (scale_square z Z0) as SQ.
 assert (A:4*(mdeZ (Z.of_nat z)+1)+12*Z.of_nat z+64<=p4 z) by (unfold mdeZ;nia).
 unfold vendV,phase4. cbv zeta.
 assert (H:lval [0%nat] z J=J+2) by (unfold lval;rewrite B;change (hv [0%nat]) with 0;lia).
 rewrite H. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
Theorem behind5 q p I g : scales5 q p -> within5 q I -> p4 (p+q)<=Z.of_nat g ->
 StepOKC (awake q p I) (fbehindV p g) (length (fbVL p g))
    (out5 (p+q) (trainValue4 q p I) g).
Proof.
 intros H M G.
 destruct (wake5_guards _ _ _ H M) as (_ & _ & _ & _ & _ & _ & Gate & _).
 pose proof (train5 q p _ (proj1 H) (proj2 H) Gate) as T.
 pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 destruct (train5_bounds _ _ _ H M) as (B & A & U).
 assert (K:(10<=p+q)%nat) by (destruct H as ((P & _) & _);lia).
 pose proof (vendVC_ok _ _ _ (end5_guard _ _ g K B A U G)) as D. rewrite Nat2N.id in D.
 rewrite fbVL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
