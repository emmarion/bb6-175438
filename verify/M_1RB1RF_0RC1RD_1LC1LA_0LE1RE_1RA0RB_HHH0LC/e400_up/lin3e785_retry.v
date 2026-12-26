From BusyCoq Require Individual62 TM.
From L3 Require lin3e41_tow lin3e570_row lin3e584_row lin3e635_stream lin3e636_ports lin3e647_cut lin3e653_find lin3e666_tail lin3e667_prof lin3e674_clock lin3e729_caller lin3e766_roll lin3e766_view lin3e783_service lin3e783_test lin3e785_ready lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e570_row lin3e635_stream lin3e636_ports lin3e647_cut lin3e653_find lin3e666_tail lin3e667_prof lin3e674_clock lin3e729_caller.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_view lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque retryTest retryRow retryParent.
From L3 Require Import lin3e584_row lin3e783_test lin3e783_service lin3e785_ready.
Local Open Scope nat_scope.
Lemma retry_early n k z b r B m h A D Q :
 let d:=profile k z in let u:=limitAt d r m in let j:=(u-h-4)/4 in
 1<=z -> k=z+S b+6 ->
 rowTerms k z r (S b) B -> capped n D Q d r m A ->
 (h=3 \/ h=5) -> flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 retryTest d r (3+z) m u -> 0<j ->
 forall R c, shifted A d r h R j [] c ->
 exists dst,c -[tm]->* dst /\ A (retryParent d r h u m R) m [] dst.
Proof.
 intros d u j Z0 K F Cap Choice Flex Walk Pay J R c (a & (P & E & Tl) & C).
 pose proof (proj1 (proj1 Cap)) as Flat.
 pose proof (input_rules k z _ _ _ h Z0 K F) as Rules.
 pose proof (limit_spec d r m) as H. fold u in H.
 assert (W:h+4<=u).
 { unfold j in J. pose proof (Nat.Div0.mul_div_le (u-h-4) 4). lia. }
 pose proof (rise_cost d r m h j eq_refl W) as Tail. fold u in Tail.
 destruct (last_quiet A d r u (parent_age h j) R a c
   (fun R0 i v c0 q e p w L => Flat R0 i v c0 q e p w (Nat.le_trans _ _ _ L (proj1 H)))
   Tail (fun i I=>proj1 (proj2 (proj2 Rules)) i (proj2 (proj2 H) i (proj2 I))) P
   ltac:(rewrite E;reflexivity) C) as (mid & w & Step & Next & Pres & Vis & T).
 rewrite E in Vis.
 destruct (retry_parent A d r (3+z) h u m R w mid Flex Walk Choice Tail H
   (ready_early k z r (S b) B m Z0 K F)
   Pay Next Pres (eq_trans T Tl) Vis) as (dst & Run & End).
 exists dst. exact (conj (evstep_trans _ _ _ _ Step Run) End).
Qed.
