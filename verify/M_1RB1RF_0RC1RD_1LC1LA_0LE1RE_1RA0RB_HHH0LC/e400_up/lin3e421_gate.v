From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e257_peak lin3e257_jump lin3e391_top lin3e230_cost lin3e230_tight lin3e391_range lin3e391_narrow lin3e421_seed lin3e277_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma narrow_iff d x top : RegA (dP d) -> narrow d x top ->
 (last_test d x top <-> 2*gap_at (dP d) top<p4 (S (Pnx (dP d)))).
Proof.
 destruct top as [[[i G] [g|]] [f|]];intros R U;try contradiction.
 split;[intros (_ & _ & B);exact B|].
 intros B. exact (conj (Nat.le_trans 5 976 _ ltac:(lia) (proj1 (proj1 R))) (conj (proj2 U) B)).
Qed.
Definition born_gate d r u x top :=
 let P:=dP d in let y:=born_mass P u in
 let b:=sizeTest d (r,born_fields d u) in
 narrow d x top /\ gap_at P top=thirdGap P (frozen P y 0 b) /\
 gap_at P top<=Z.of_nat y+32*p4 P /\
 (last_test d x top <-> 2*thirdGap P (frozen P y 0 b)<p4 (S (Pnx P))).
Local Opaque jumpR gap_at narrow sizeTest.
Theorem two_visits d r u x top :
 LvD d -> RegA (dP d) -> 0<=u -> top_budget d r (born_fields d u) 3 ->
 (x,top)=jumpR d r (born_fields d u) 2 ->
 born_gate d r u x top.
Proof.
 intros D R U T Eq.
 pose proof (born_narrow d r u D R T) as H.
 pose proof (born_gap d r u U R) as E.
 cbv zeta in H,E. rewrite <-Eq in H,E. cbn [fst snd] in H,E.
 destruct (born_tests d r u D T) as (A & B & _). change (0<=sizeTest d (r,born_fields d u)) in A.
 split;[exact H|]. split;[exact E|]. split.
 - rewrite E. exact (upper_at d _ 0 _ D R (Z.le_trans _ _ _ (Z.le_refl 0) (Z.le_trans _ _ _ (Z.mul_nonneg_nonneg 4 _ ltac:(lia) A) B)) A).
 - rewrite <-E. exact (narrow_iff _ _ _ R H).
Qed.
