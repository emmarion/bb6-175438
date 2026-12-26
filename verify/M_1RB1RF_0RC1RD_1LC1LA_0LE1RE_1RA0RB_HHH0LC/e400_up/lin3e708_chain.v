From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e108_l1s lin3e708_shape lin3e708_spacing lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves lin3e705_trail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive series k G n : nat -> nat -> list obL -> Prop :=
| base m o : 1<=m -> m+2<=n -> emitted k G n m o ->
 series k G n (m+1) 1 [o]
| extend t u tail m o : series k G n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 series k G n (m+1) (S u) (o::tail).
Lemma trail_extend k G n ms :
 3<=k ->
 forall i t u os,
 series k G n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 series k G n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extend _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem trail_series k i n G ms :
 3<=k -> ms<>[] -> spaced 2 n ms -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z -> trlOK k i n G ms ->
 series k G n (trlN n ms) (length ms) (trlO k i n G [] ms).
Proof.
 intros K N W E C T. destruct ms as [|[m a] ms];[contradiction|].
 destruct W as (V & W).
 destruct (one_emitted k i n _ m a ms K V E C T) as (D & X & Y & R).
 assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
 pose proof (base _ _ _ _ _ M V D) as H.
 pose proof (trail_extend k G n ms K _ _ _ _ H W X Y R) as P.
 destruct a;exact P.
Qed.
Theorem plan_series k y b v i n G :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 final_count (cqK k) (start_at k y) b v+2<=n ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 series k G n (b+1) (S v) (trlO k i n G [] (plan k y v)).
Proof.
 intros K B A T Z E L C.
 pose proof (plan_length k y v) as D.
 assert (N:plan k y v<>[]) by (intro J;rewrite J in D;discriminate).
 pose proof (trail_series k i n G _ K N (plan_space _ _ _ _ _ B A T) E C
    (schedule_ready _ _ _ _ _ _ _ K B A T Z E L)) as H.
 rewrite D,(last_count _ _ _ _ _ B A) in H. exact H.
Qed.
