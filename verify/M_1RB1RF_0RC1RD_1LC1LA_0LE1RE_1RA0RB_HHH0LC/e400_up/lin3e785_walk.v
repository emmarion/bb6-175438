From L3 Require lin3e41_tow lin3e570_row lin3e584_row lin3e634_seed lin3e635_stream lin3e636_ports lin3e647_cut lin3e648_wide lin3e653_find lin3e666_tail lin3e667_prof lin3e674_child lin3e674_clock lin3e781_shift lin3e783_service lin3e783_test.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e570_row lin3e635_stream lin3e634_seed lin3e636_ports lin3e647_cut lin3e648_wide lin3e653_find lin3e666_tail lin3e667_prof lin3e674_clock lin3e674_child.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount next_input lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e584_row lin3e783_test lin3e783_service lin3e781_shift.
Local Open Scope nat_scope.
Lemma walk_early n k z b r B m h A D Q :
 let d:=profile k z in let u:=limitAt d r m in let j:=(u-h-4)/4 in
 1<=z -> k=z+S b+6 ->
 rowTerms k z r (S b) B -> capped n D Q d r m A ->
 (h=3 \/ h=5) -> flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 0<j ->
 flexible (dP (profile k (S z))) (shifted A d r h) /\
 walkingVisits (dP (profile k (S z))) (rowIn (profile k (S z)) (next_input d r h)) j (shifted A d r h).
Proof.
 intros d u j Z0 K F Cap Choice Flex Walk J.
 pose proof (proj1 (proj1 Cap)) as Flat.
 pose proof (input_rules k z _ _ _ h Z0 K F) as Rules.
 pose proof (limit_spec d r m) as H. fold u in H.
 assert (W:h+4<=u).
 { unfold j in J. pose proof (Nat.Div0.mul_div_le (u-h-4) 4). lia. }
 pose proof (rise_cost d r m h j eq_refl W) as Tail. fold u in Tail.
 split.
 - rewrite (proj1 (profile_next k z)). exact (flexible_child _ _ _ _ _ eq_refl Flex).
 - pose proof (proj1 H) as U.
   refine (walking_child d r h (profile k (S z)) j A
      (proj1 (proj2 (profiles k z ltac:(lia) ltac:(lia)))) (profile_next k z)
      ltac:(lia) ltac:(destruct Choice as [->| ->];reflexivity) _ _ _).
   + intros t J0. apply (proj1 (proj2 (proj2 (proj2 Rules)))).
     intros i I0. apply (proj1 (proj2 (proj2 Rules))), (proj2 (proj2 H)).
     unfold parent_age in *. lia.
   + intros Rt a t src q e p w I0. exact (Flat Rt a t src q e p w ltac:(lia)).
   + exact (fun Rt a t src w T I0 => Walk Rt a t src w T ltac:(lia)).
Qed.
Lemma prepaid_flexible P A : flexible P A -> flexible P (prepaid A).
Proof.
 intros F R [|j] t c T w H Eq;[contradiction|exact (F _ _ _ _ T w H Eq)].
Qed.
Lemma prepaid_walk P f g m A :
 (forall j,f (S j)=g j) -> walkingVisits P g m A -> walkingVisits P f (S m) (prepaid A).
Proof.
 intros E Walk R [|j] t c v T J H W;[contradiction|].
 rewrite E in W. exact (Walk R j t c v T ltac:(lia) H W).
Qed.
