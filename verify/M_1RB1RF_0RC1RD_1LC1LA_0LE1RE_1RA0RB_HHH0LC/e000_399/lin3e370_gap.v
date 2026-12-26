From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e216_room lin3e92_crossz lin3e92_inv lin3e212_cost lin3e220_merge lin3e220_branches lin3e220_choice lin3e222_guard lin3e222_child lin3e221_blocks lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e224_rear lin3e370_prime lin3e104_cst lin3e38_sz lin3e38_l1c lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma range_placement ka i t x z :
 (3<=ka)%nat -> enables ka i t -> (upperP ka+5<=z)%nat ->
 p4 (S z)<=Z.of_nat x<=120*p4 z ->
 let w:=lowerGap ka i t (N.of_nat x) in 2*p4 z<=Z.of_nat w<=120*p4 z.
Proof.
 intros H E S0 (L & U) w.
 pose proof (compare_p4 (upperP ka) z ltac:(lia)).
 pose proof (four_pos (upperP ka)). rewrite fourS in L.
 destruct (lower_room ka i t (N.of_nat x) H E ltac:(lia)) as (_ & _ & C).
 pose proof (capK_big ka H).
 destruct E as (V & B).
 destruct (remT_range ka H i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) B) as (G & _).
 pose proof (compare_p4 (S (S (S (PK ka)))) z ltac:(unfold upperP,Pnx in S0;lia)) as A.
 rewrite !fourS in A. pose proof (lin3e17_law.LpN_Z (PK ka)) as T.
 rewrite <-p4_eq,fourS in T. fold w in C.
 split;[unfold w,lowerGap;lia|lia].
Qed.
Lemma cycle_smaller ka i t w :
 (3<=ka)%nat -> gates ka i t ->
 Z.of_nat (afterChild ka (cycleRear ka i t w))<=Z.of_nat w.
Proof.
 intros K (_ & ((V & B) & _ & _) & _).
 destruct (remT_range ka K (i+2) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) B) as (A & _).
 pose proof (merge_floor (PK ka) (szPL ka 0 K) (remT ka (i+2) (2+S t)) ltac:(lia)) as T.
 change (4^Z.of_nat (sizeM ka)<billM ka (i+2) (S (2+t))) in T. rewrite <-p4_eq in T.
 pose proof (four_pos (sizeM ka)).
 pose proof (ccU_K ka K) as D.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as Y. rewrite <-p4_eq in Y.
 pose proof (lin3e38_lvk.p4_lin (S (childWidth ka)) ltac:(unfold childWidth,PK;lia)) as F.
 rewrite <-p4_eq in F. unfold childWidth in Y,F.
 unfold afterChild,cycleRear,residueM,remain,signedM. lia.
Qed.
Lemma remainder_bound ka i t w s m z :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 Z.of_nat w<=120*p4 z ->
 Z.of_nat (remainderAt ka i t w s)<=120*p4 z.
Proof.
 intros K T C W. pose proof (cycle_smaller _ _ _ w K T).
 pose proof (proj1 C) as Q. rewrite upperSize in Q.
 pose proof (proj1 (expense_limit _ _ (regP2 ka K) Q)).
 unfold remainderAt,upperRemainder,gapUpper,upperCost,upperP in *. lia.
Qed.
