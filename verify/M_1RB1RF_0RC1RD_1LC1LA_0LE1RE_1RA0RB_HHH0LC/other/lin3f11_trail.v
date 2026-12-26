From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e108_l1s lin3e94_trunc lin3e708_power lin3e708_shape.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e134_fast lin3e708_spacing lin3e478_ratio lin3e478_seed lin3e478_moves lin3e705_trail lin3f01_tight lin3f11_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem one_full k i n G m ms :
 3<=k -> m+1<=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,None)::ms) ->
 emitted k G n m (emit k i n G m None) /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T.
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 cbn [trlOK] in T.
 destruct T as (M & B & A & Next). split;[|split;[unfold expOK in *;lia|auto]].
 replace (m+3) with (S (m+2)) in Y,A by lia.
 destruct (full_price k (i+2) (m+2) K ltac:(lia) Y B A) as (D & R).
 unfold emit,objT. replace (m+3) with (S (m+2)) by lia.
 apply long_unit;[exact D|exact R| |].
 + apply markers_paid with (n:=n);try assumption;lia.
 + rewrite length_map,length_seq. lia.
Qed.
Lemma trail_extendW k G n ms :
 3<=k ->
 forall i t u os,
 seriesW k G n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesW k G n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendW _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem trail_seriesW k i n G m a ms :
 3<=k -> spaced 1 n ((m,a)::ms) -> (m+2<=n \/ a=None) -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z -> trlOK k i n G ((m,a)::ms) ->
 seriesW k G n (trlN n ((m,a)::ms)) (S (length ms)) (trlO k i n G [] ((m,a)::ms)).
Proof.
 intros K (V & W) S E C T.
 assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
 assert (Q:emitted k G n m (emit k i n G m a) /\
  expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
  trlOK k (i+2) (m+1) (L6K k) ms).
 { destruct S as [S|S].
   - exact (one_emitted k i n _ m a ms K S E C T).
   - subst a. exact (one_full k i n _ m ms K ltac:(lia) E C T). }
 destruct Q as (D & X & Y & R).
 pose proof (baseW k G n m _ M V D) as H.
 pose proof (trail_extendW k G n ms K _ _ _ _ H W X Y R) as P.
 destruct a;exact P.
Qed.
Lemma plan_head k y a v :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 exists tl,plan k y v=(firstCount k y a v,firstTag k y a v)::tl.
Proof.
 intros A B. destruct (all_schedules k y a v A B) as (_ & _ & (tl & E) & _).
 exists (List.map fst tl). unfold plan. rewrite E. reflexivity.
Qed.
Lemma plan_spaceW k y a v n :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 firstCount k y a v+1<=n -> spaced 1 n (plan k y v).
Proof.
 intros A B N. unfold firstCount in N. unfold plan,endW. cbn [genR].
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0)%Z with 1%Z in T. unfold start_at in *. rewrite T.
 refine (gen_space _ _ _ _ _ _ B _ 1 n N).
 intros d j J. cbn [spaced List.map fst]. auto.
Qed.
Theorem plan_seriesW k y b v i n G :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 firstCount k y b v+1<=n ->
 (firstCount k y b v+2<=n \/ firstTag k y b v=None) ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 seriesW k G n (b+1) (S v) (trlO k i n G [] (plan k y v)).
Proof.
 intros K B A T S Z E L C.
 assert (R:firstRoom k y b v n).
 { destruct S as [S|S];[exact (slack_room _ _ _ _ _ S)|exact (full_room _ _ _ _ _ S)]. }
 pose proof (tight_ready k y b v i n G K B A T R Z E L) as Ok.
 pose proof (plan_spaceW k y b v n B A T) as Sp.
 pose proof (plan_length k y v) as D.
 pose proof (last_count k y b v n B A) as Last.
 destruct (plan_head k y b v B A) as (tl & P). rewrite P in *.
 cbn [length] in D.
 pose proof (trail_seriesW k i n G _ _ tl K Sp S E C Ok) as H.
 rewrite Last in H. replace (length tl) with v in H by lia. exact H.
Qed.
