From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e216_room lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_forget lin3e257_jump lin3e258_forecast lin3e289_part lin3e391_top lin3e230_cost lin3e391_range lin3e391_narrow lin3e261_birth lin3e297_threshold lin3e271_full lin3e214_end lin3e257_div lin3e297_interval lin3e412_range lin3e299_loose lin3e306_gap lin3e292_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cleared_slim d r i y :
 let f:=fun k=>sizeTest d (atR d k (r,cleared i y)) in
 let z:=jumpR d r (cleared i y) 3 in
 narrow d (fst z) (snd z)=slim (dP d) (f 3%nat) (train_cost (dP d) (f 1%nat) (f 2%nat)).
Proof.
 unfold jumpR. change (3 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers cleared localNext narrow train_cost slim].
 reflexivity.
Qed.
Lemma cleared_narrow d r i y :
 LvD d -> RegA (dP d) -> top_budget d r (cleared i y) 4 ->
 let z:=jumpR d r (cleared i y) 3 in narrow d (fst z) (snd z).
Proof.
 intros D R H z.
 destruct (marked_pair d r i y 4 D ltac:(lia) H) as (A & _ & B & _).
 set (f:=fun k=>sizeTest d (atR d k (r,cleared i y))).
 change (0<=f 1%nat) in B.
 destruct H as [N [M _]].
 assert (X:forall i,(i<4)%nat -> f i<=dM d) by exact (earlier _ _ _ _ D N M).
 assert (Y:forall i j,(i<=j)%nat -> f i<=f j) by
   (intros;apply peak;[exact (proj1 (proj2 D))|exact N|assumption]).
 pose proof (narrow_value d (f 1%nat) (f 2%nat) (f 3%nat) D R
   (conj B (Y 1%nat 3%nat ltac:(lia))) (Z.le_trans _ _ _ B (Y 1%nat 2%nat ltac:(lia)))
   (X 2%nat ltac:(lia)) (X 3%nat ltac:(lia))) as T.
 unfold z. rewrite cleared_slim. exact T.
Qed.
Lemma narrow_bill d r v :
 let P:=dP d in RegA P -> narrow d r v ->
 gap_at P v-8*p4 (S (Pnx P))<=forecast d r v<=gap_at P v.
Proof.
 intros P R H. destruct v as [[[j G] [g|]] [gf|]];try contradiction.
 change (slim P (outR d r j) g) in H. destruct H as [A B].
 rewrite p4_eq in B.
 pose proof (bill_interval P (outR d r j) g R A ltac:(lia)) as [L U].
 change (thirdGap P gf-8*p4 (S (Pnx P))<=
    thirdGap P gf-bill P (outR d r j) g/15<=thirdGap P gf). lia.
Qed.
Definition loose_offer Q u :=
 short_gap Q u /\ 8*p4 (S Q)<u<200*p4 (Q+Q).
Lemma loose_bounds Q span u :
 RegA Q -> separation (S Q) span ->
 8*p4 (S Q)<u -> 2*u<=16386*p4 (span+S Q) -> loose_offer Q u.
Proof.
 intros R B A T. split.
 - apply (saved_gap Q span u R B);[pose proof (toll_room _ (proj1 R));lia|exact T].
 - split;[exact A|].
   pose proof (compare_p4 (4+(span+S Q)) (Q+Q) ltac:(unfold separation in B;lia)) as U.
   rewrite p4plus in U. change (p4 4) with 256 in U.
   pose proof (four_pos (span+S Q)). lia.
Qed.
Theorem no_seed e u :
 RegA (dP e) -> 0<=dM e -> loose_offer (dP e) u ->
 ~seedRoom e u /\ ~InvLd e (seedRow e u).
Proof.
 intros R M (_ & A & B). split.
 - intro T. pose proof (birth_floor _ _ R M T). lia.
 - apply reject;try assumption. pose proof (four_pos (S (dP e))). lia.
Qed.
