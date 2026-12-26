From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_forget lin3e257_jump lin3e289_part lin3e391_top lin3e230_cost lin3e230_tight lin3e227_upper lin3e9_inv lin3e391_range lin3e391_narrow lin3e261_birth lin3e288_class lin3e297_threshold lin3e271_full.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition born_fields d u := brief (seedRow d u).
Definition born_mass P u := Z.to_nat (u+KR P+6).
Lemma born_tests d r u :
 let f:=fun i=>sizeTest d (atR d i (r,born_fields d u)) in
 LvD d -> top_budget d r (born_fields d u) 3 ->
 0<=f 0%nat /\ 4*f 0%nat<=4^Z.of_nat (dP d) /\
 0<=f 1%nat /\ f 1%nat<=dM d /\ f 0%nat<=f 2%nat /\ f 2%nat<=dM d.
Proof.
 intros f D (N & M & s & H & I & F).
 assert (X:forall i,(i<3)%nat -> f i<=dM d) by exact (earlier _ _ _ _ D N M).
 assert (Y:forall i j,(i<=j)%nat -> f i<=f j) by
   (intros;apply peak;[exact (proj1 (proj2 D))|exact N|assumption]).
 pose proof (X 0%nat ltac:(lia)) as A.
 assert (P:0<=f 0%nat).
 { change (0<=sizeTest d (r,born_fields d u)).
   change (sizeTest d (r,born_fields d u)<=dM d) in A. rewrite <-H in A |- *.
   exact (proj1 (proj2 (valid_size d s r D I F A))). }
 pose proof (max_width d D). pose proof (Y 0%nat 1%nat ltac:(lia)).
 pose proof (Y 0%nat 2%nat ltac:(lia)). pose proof (X 1%nat ltac:(lia)).
 pose proof (X 2%nat ltac:(lia)). lia.
Qed.
Lemma born_slim d r u :
 let f:=fun i=>sizeTest d (atR d i (r,born_fields d u)) in
 let z:=jumpR d r (born_fields d u) 2 in
 narrow d (fst z) (snd z)=slim (dP d) (f 2%nat) (train_cost (dP d) (f 0%nat) (f 1%nat)).
Proof.
 unfold jumpR. change (2 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers born_fields seedRow brief localNext narrow train_cost slim length].
 reflexivity.
Qed.
Lemma born_narrow d r u :
 let z:=jumpR d r (born_fields d u) 2 in
 LvD d -> RegA (dP d) -> top_budget d r (born_fields d u) 3 ->
 narrow d (fst z) (snd z).
Proof.
 intros z D R T.
 destruct (born_tests _ _ _ D T) as (A & _ & B & C & X & Y).
 set (f:=fun i=>sizeTest d (atR d i (r,born_fields d u))).
 unfold z. rewrite born_slim.
 exact (narrow_value d _ _ _ D R (conj A X) B C Y).
Qed.
Lemma born_gap d r u :
 let P:=dP d in let y:=born_mass P u in let b:=sizeTest d (r,born_fields d u) in
 0<=u -> RegA P ->
 gap_at P (snd (jumpR d r (born_fields d u) 2))=thirdGap P (frozen P y 0 b).
Proof.
 intros P y b U R. pose proof (proj1 (costs_positive P (proj1 R))).
 assert (E:gz (N.of_nat (y-2))+4*0-KR P-tollL P=u-tollL P).
 { unfold gz,y,born_mass. lia. }
 unfold frozen. rewrite E. unfold jumpR. change (2 <? 6)%nat with true.
 cbv beta iota zeta delta [b P atR Nat.iter sizeTest moveR fst snd markers born_fields seedRow brief localNext gap_at length].
 reflexivity.
Qed.
