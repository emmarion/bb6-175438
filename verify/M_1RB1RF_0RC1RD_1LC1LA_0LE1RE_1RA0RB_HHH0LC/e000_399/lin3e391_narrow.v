From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_sz lin3e41_tow lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_forget lin3e257_jump lin3e289_part lin3e391_top lin3e391_range lin3e391_margin lin3e288_class lin3e229_hit lin3e271_full lin3e277_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque hitCost hitValue train_cost.
Lemma narrow_value d b c x :
 let P:=dP d in
 LvD d -> RegA P -> 0<=b<=x -> 0<=c -> c<=dM d -> x<=dM d ->
 0<=hitValue P x (Z.of_N (train_cost P b c)) /\
 4*hitValue P x (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P D [R _] B C U V.
 pose proof (max_width d D) as W. fold P in W.
 pose proof (train_price _ b c D (proj1 B) C) as T. fold P in T.
 rewrite T,hit_closed by exact R.
 split;[exact (proj1 (hit_band _ _ _ _ R B C ltac:(lia) ltac:(lia)))|].
 rewrite p4_eq. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R).
 assert (E:4*x<=4^Z.of_nat P) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) E). nia.
Qed.
Definition narrow d r (v:fields) :=
 match v with
 | (j,_,Some g,Some _) =>
    let H:=hitValue (dP d) (outR d r j) (Z.of_N g) in
    0<=H /\ 4*H<=p4 (2*S (dP d)+2)
 | _=>False
 end.
Definition slim P x g := 0<=hitValue P x (Z.of_N g) /\
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2).
Lemma slim_at d r y :
 let f:=fun i=>sizeTest d (atR d i (r,empty_fields y)) in
 let z:=jumpR d r (empty_fields y) 3 in
 narrow d (fst z) (snd z)=slim (dP d) (f 3%nat) (train_cost (dP d) (f 1%nat) (f 2%nat)).
Proof.
 unfold jumpR. change (3 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers empty_fields localNext narrow train_cost slim].
 reflexivity.
Qed.
Lemma narrow_three d r y :
 LvD d -> RegA (dP d) -> top_budget d r (empty_fields y) 4 ->
 let z:=jumpR d r (empty_fields y) 3 in narrow d (fst z) (snd z).
Proof.
 intros D R H z.
 destruct (first_pair d r y 4 D ltac:(lia) H) as (A & _ & B & _).
 set (f:=fun i=>sizeTest d (atR d i (r,empty_fields y))).
 change (0<=f 1%nat) in B.
 destruct H as [N [M _]].
 assert (X:forall i,(i<4)%nat -> f i<=dM d) by exact (earlier _ _ _ _ D N M).
 assert (Y:forall i j,(i<=j)%nat -> f i<=f j) by
   (intros;apply peak;[exact (proj1 (proj2 D))|exact N|assumption]).
 pose proof (narrow_value d (f 1%nat) (f 2%nat) (f 3%nat) D R
   (conj B (Y 1%nat 3%nat ltac:(lia))) (Z.le_trans _ _ _ B (Y 1%nat 2%nat ltac:(lia)))
   (X 2%nat ltac:(lia)) (X 3%nat ltac:(lia))) as T.
 unfold z. rewrite slim_at. exact T.
Qed.
Lemma narrow_stop d e r v :
 RegA (dP d) -> gap_band (dP d) e (gap_at (dP d) v) -> narrow d r v -> last_test d r v.
Proof.
 destruct v as [[[n g] [a|]] [b|]];intros R G U;try contradiction.
 exact (conj (Nat.le_trans 5 976 _ ltac:(lia) (proj1 (proj1 R))) (conj (proj2 U) (proj2 G))).
Qed.
Lemma short_three d e r y :
 let P:=dP d in let z:=jumpR d r (empty_fields y) 3 in
 LvD d -> RegA P -> (2*P+7<=e /\ e+3<=Pnx P)%nat ->
 p4 (S e)<=Z.of_nat y<=16*p4 e -> top_budget d r (empty_fields y) 4 ->
 gap_band P e (gap_at P (snd z)) /\
 narrow d (fst z) (snd z) /\ last_test d (fst z) (snd z).
Proof.
 intros P z D R S0 Y H.
 pose proof (budget_band d e r y D R S0 Y H) as G.
 pose proof (narrow_three d r y D R H) as U.
 exact (conj G (conj U (narrow_stop d e _ _ R G U))).
Qed.
