From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e230_tight lin3e213_train lin3e214_end lin3e230_cost lin3e227_upper lin3e42_fast lin3e34_tr lin3e288_reserve.
Import ListNotations.
From L3 Require Import lin3e297_threshold lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma saved_bounds P G a b :
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<=Z.of_N G+4*a.
Proof.
 intros R A B U. destruct (cost_child P R) as (_ & I0 & C).
 pose proof (cost_merge _ _ R U) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite p4plus in V,Pos |- *.
 unfold thirdGap,save,hold,gz. cbv zeta. unfold MRof in M,V.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 lia.
Qed.
