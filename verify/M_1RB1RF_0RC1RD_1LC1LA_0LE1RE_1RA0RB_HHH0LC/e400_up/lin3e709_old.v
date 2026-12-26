From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s lin3e94_trunc lin3e708_lean lin3e709_body lin3e709_edge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_full k i n G m a tl :
 3<=k -> 5<=n -> expOK i (2+n) ->
 (8*Yq k i (2+n)<2^pK k<=10*Yq k i (2+n))%Z ->
 trlOK k i n G ((m,a)::tl) -> m=n-4 /\ a=None.
Proof.
 intros K N E W T.
 destruct (four_short _ _ _ K N E W) as (B & D).
 assert (A:1<=m<n /\ (capK k<=tokJ k (i+2) (m+2) /\ tokJ k (i+2) (m+3)<capK k)%Z).
 { destruct a as [p|];cbn [trlOK] in T.
   - destruct T as (M & I & H & U & C & _ & Hi & _).
     split;[lia|]. split;[assumption|].
     eapply Z.le_lt_trans;[exact Hi|]. apply small_lean;try assumption.
     unfold hK in H. destruct (Nat.odd k);lia.
   - pose proof (large_scale k K).
     pose proof (capK_L k K). lia. }
 destruct A as ((M & J) & P & U).
 assert (L:m=n-4).
 { unfold expOK in E. destruct (Nat.lt_trichotomy (m+2) (n-2)) as [X|[X|X]];[|lia|].
   - pose proof (tokJ_anti k (i+2) (m+3) (n-2) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
   - pose proof (tokJ_anti k (i+2) (n-1) (m+2) ltac:(lia) ltac:(lia) ltac:(lia)).
     pose proof (capK_L k K). lia. }
 split;[exact L|]. destruct a as [p|];[|reflexivity].
 cbn [trlOK] in T. replace (m+3) with (n-1) in T by lia.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma oldest k ms : forall i n G os pre o x,
 trlO k i n G (os++[x]) ms=pre++[o] -> x=o.
Proof.
 induction ms as [|[m [p|]] tl IH];intros i n G os pre o x H.
 - exact (proj2 (app_inj_tail _ _ _ _ H)).
 - exact (IH (i+2) (m+1) (L6K k) (leanT k i n m p G::os) pre o x H).
 - exact (IH (i+2) (m+1) (L6K k) (OFull (objT k i n m G)::os) pre o x H).
Qed.
Definition three k i n := map (mark k i) (seq (n-1) 3).
Theorem pending_exact k ms i n G pre o :
 3<=k -> 5<=n -> expOK i (2+n) ->
 (8*Yq k i (2+n)<2^pK k<=10*Yq k i (2+n))%Z ->
 trlOK k i n G ms -> trlO k i n G [] ms=pre++[o] ->
 pending o=three k i n++[G].
Proof.
 intros K N E W T H.
 destruct ms as [|[m a] tl].
 - cbn [trlO] in H. destruct pre;discriminate.
 - destruct (first_full k i n G m a tl K N E W T) as (-> & ->).
   cbn [trlO] in H.
   pose proof (oldest k tl (i+2) (n-4+1) (L6K k) [] pre o _ H) as Eq.
   rewrite <-Eq. unfold objT,three. cbn [pending].
   replace (n-4+3) with (n-1) by lia. replace (n-S (n-4)) with 3 by lia.
   reflexivity.
Qed.
