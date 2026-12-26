From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e257_div lin3e229_hit lin3e230_cost lin3e227_upper lin3e34_tr lin3e274_return lin3e42_fast lin3e216_room lin3e20_zone lin3m2_ahalf lin3e214_end lin3e213_train lin3e230_tight lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rich P (G:N) := 4096*(p4 P*p4 P)<=Z.of_N G.
Lemma rich_return P x g :
 RegA P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 rich P (Z.to_N (token P x g)-2)%N.
Proof.
 intros R H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (compare_p4 (P+P+7) (S (Pnx P)) ltac:(unfold Pnx;lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384 in D.
 pose proof (four_pos P) as F.
 assert (0<=p4 P*p4 P) by nia. unfold rich. lia.
Qed.
Definition hold P G a := Z.to_N (gz G+4*a-KR P-tollL P).
Definition save P G a b :=
 let q:=(2*S P+2)%nat in
 Z.to_N (Z.of_N (hold P G a)-4-(128*4^Z.of_nat P*b+PEc (S P) (KR P) true-
   psi (FE q tE) 0)-Z.of_nat (cOv q)).
Lemma rich_gap P G a b :
 RegA P -> rich P G -> 0<=a -> 4*b<=4^Z.of_nat P ->
 0<=thirdGap P (save P G a b).
Proof.
 intros D H A U.
 destruct (cost_child P D) as (_ & _ & C).
 pose proof (cost_merge _ _ D U) as M.
 unfold rich in H. unfold thirdGap,save,hold,gz. cbv zeta. unfold MRof in M.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 assert (0<=p4 P*p4 P) by (pose proof (four_pos P);nia). lia.
Qed.
