From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e570_row lin3e584_row lin3e634_seed lin3e635_stream lin3e636_ports lin3e637_depth lin3e644_row lin3e647_cut lin3e648_rules lin3e653_find lin3e653_site lin3e666_tail lin3e667_prof lin3e671_return lin3e674_clock lin3e729_caller lin3e729_ready lin3e764_clock lin3e764_keep lin3e764_pass lin3e765_high lin3e766_roll lin3e766_view lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e570_row lin3e635_stream lin3e634_seed lin3e636_ports lin3e637_depth lin3e644_row lin3e647_cut lin3e648_rules lin3e653_find lin3e666_tail lin3e667_prof lin3e671_return lin3e674_clock lin3e729_caller lin3e729_ready lin3e764_pass.
Import ListNotations.
From L3 Require Import lin3e764_keep lin3e764_clock lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount next_input lin3e695_turn.firstTest finalPrice deepState.
From L3 Require Import lin3e766_view lin3e766_roll lin3e765_high.
Local Open Scope nat_scope.
Local Opaque retryTest retryRow retryParent.
Lemma retry_shift n k z b r B m h A D Q :
 let d:=profile k z in let u:=limitAt d r m in let j:=(u-h-4)/4 in
 1<=z -> k=z+S b+6 ->
 rowFacts k z r (S b) B -> capped n D Q d r m A ->
 (h=3 \/ h=5) -> flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 retryTest d r (3+z) m u -> 0<j ->
 forall R c, shifted A d r h R j [] c ->
 exists dst,c -[tm]->* dst /\ A (retryParent d r h u m R) m [] dst.
Proof.
 intros d u j Z0 K F Cap Choice Flex Walk Pay J R c (a & (P & E & Tl) & C).
 pose proof (proj1 (proj1 Cap)) as Flat.
 pose proof (profile_rules k z _ _ _ h ltac:(lia) ltac:(lia) F ltac:(lia)) as Rules.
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
   (ready_higher k z r (S b) B m ltac:(lia) K F ltac:(lia))
   Pay Next Pres (eq_trans T Tl) Vis) as (dst & Run & End).
 exists dst. exact (conj (evstep_trans _ _ _ _ Step Run) End).
Qed.
Fixpoint nextRuns k z b r m T {struct b} :=
 match b with
 | 0 => T
 | S a =>
   let d:=profile k z in let h:=lin3e653_site.stride z in let u:=limitAt d r m in
   retryParent d r h u m (nextRuns k (S z) a (next_input d r h) ((u-h-4)/4) T)
 end.
Theorem higher_retry start n k b z r B m A D Q s :
 k=level n -> S (S start)<=z -> k=z+b+6 -> S D=3+z -> timedZ start (S D) Q ->
 rowFacts k z r b B -> trackedZ start n s D Q (profile k z) r m A ->
 horizon b 10<=m<horizon b 11 ->
 flexible (dP (profile k z)) A -> walkingVisits (dP (profile k z)) (rowIn (profile k z) r) m A -> higherTests retryTest k z b r m ->
 forall R w c, deepState (profile k) z r b A R 10 w c ->
 exists dst, c -[tm]->* dst /\ A (nextRuns k z b r m (runsZ (dP (profile k (z+b))) w R)) m [] dst.
Proof.
 induction b as [|b IH] in z,r,B,m,A,D,Q,s |- *;intros E Z0 K I0 T F V L Flex Walk Test R w c Start.
 - cbn [horizon] in L. assert (m=10) by lia. subst m. rewrite Nat.add_0_r. exists c. split;[apply evstep_refl|].
   exact (Flex R 10 w c _ [] Start eq_refl).
 - destruct (pin_passZ start n k b z r B 5 m A D Q s E ltac:(lia) K (or_intror eq_refl) I0 T F V L)
     as (C & J & G & W).
   assert (S0:lin3e653_site.stride z=5) by (unfold lin3e653_site.stride;destruct (Nat.eqb_spec z 1);lia).
   rewrite I0 in T. pose proof (time_step start z Q ltac:(lia) T) as Y. replace (3+S z) with (S (S D)) in Y by lia. unfold strideZ in Y.
   rewrite (proj2 (Nat.eqb_neq z (S start)) ltac:(lia)) in Y.
   cbn [higherTests] in Test. rewrite S0 in Test.
   assert (Pos:0<horizon b 10).
   { destruct b; cbn [horizon]; unfold parent_age;lia. }
   destruct (walk_next n k z b r B m 5 A D Q ltac:(lia) K F (proj1 V)
     (or_intror eq_refl) Flex Walk ltac:(lia)) as (Fl & Wlk).
   destruct (IH (S z) _ C _ _ (S D) (shiftedDate Q 5) _ E ltac:(lia) ltac:(lia) ltac:(lia)
     Y G W J Fl Wlk (proj2 Test) R w c Start) as (mid & Run & Mid).
   destruct (retry_shift n k z b r B m 5 A D Q ltac:(lia) K F (proj1 V)
     (or_intror eq_refl) Flex Walk (proj1 Test) ltac:(lia) _ mid Mid) as (dst & Step & End).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Step)|].
   cbn [nextRuns]. rewrite S0. replace (z+S b) with (S z+b) by lia. exact End.
Qed.
