From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s lin3e708_lean lin3e708_shape lin3e708_spacing lin3e478_ratio lin3e478_seed lin3e478_moves lin3e705_trail lin3f01_tight lin3f11_trail lin3v09_head.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tight_gaps k i n (G:N) : nth n (GsT k i n G) 0%N=G /\ skipn (S n) (GsT k i n G)=[].
Proof.
 unfold GsT. split.
 - rewrite app_nth2 by (rewrite length_map,length_seq;lia).
   rewrite length_map,length_seq,Nat.sub_diag. reflexivity.
 - apply skipn_all2. rewrite length_app,length_map,length_seq. cbn [length]. lia.
Qed.
Theorem one_tight k i n G m p ms :
 3<=k -> S m=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,Some p)::ms) ->
 let t:=tokJ k (i+2) (m+3) in
 (1<=m /\ P0K k<=p<PK k /\ broad k (Z.to_N t-2)%N /\ (14<t)%Z) /\
 leanT k i n m p G=OLean p (PK k-p-1) (Z.to_N t) (Z.to_N (Z.of_N G-4*((t-14)/3)-12)) [] /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T t. subst n.
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 cbn [trlOK] in T.
 destruct T as (M & _ & H & U & B & Lo & Hi & _ & Next).
 assert (P:1<=p) by (unfold hK in H;destruct (Nat.odd k);lia).
 assert (A:(14<tokJ k (i+2) (m+3)<capK k)%Z).
 { split.
   - pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia.
   - eapply Z.le_lt_trans;[exact Hi|]. apply small_lean;lia. }
 destruct (lean_token k (i+2) (m+3) K ltac:(lia) Y A) as (Price & W & _).
 pose proof (lean_floor _ _ _ _ P Price Hi) as Floor.
 split;[split;[exact M|split;[lia|split;[|exact (proj1 A)]]]|split;[|split;[unfold expOK in *;lia|auto]]].
 - unfold mark in W. rewrite Z2N.inj_sub in W by lia. exact W.
 - unfold leanT. cbv zeta. destruct (tight_gaps k i (S m) G) as (J & Z). rewrite J,Z. reflexivity.
Qed.
Lemma gap_res (g:N) (x:Z) : (0<=Z.of_N g-4*x-12)%Z -> lin3e105_skel.rN (Z.to_N (Z.of_N g-4*x-12))=lin3e105_skel.rN g.
Proof.
 intro H. unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod,Z2N.id by lia.
 replace (Z.of_N g-4*x-12)%Z with (Z.of_N g+(-x-3)*4)%Z by lia. apply Z_mod_plus_full.
Qed.
Inductive seriesT k (g:N) n : nat -> nat -> list obL -> Prop :=
| baseT m p t : 1<=m -> m+1=n -> P0K k<=p<PK k -> broad k (t-2)%N ->
 seriesT k g n (m+1) 1 [OLean p (PK k-p-1) t g []]
| extendT t u tail m o : seriesT k g n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 seriesT k g n (m+1) (S u) (o::tail).
Lemma seriesT_bound k g n t u os :
 seriesT k g n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.
Lemma trail_extendT k g n ms :
 3<=k ->
 forall i t u os,
 seriesT k g n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesT k g n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendT _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem plan_seriesT k y b v i n G p :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 firstCount k y b v+1=n -> firstTag k y b v=Some p ->
 (firstRoom k y b v n \/ exactRoom k i n G) ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 seriesT k (Z.to_N (Z.of_N G-4*((tokJ k (i+2) (n+2)-14)/3)-12)) n (b+1) (S v)
  (trlO k i n G [] (plan k y v)) /\ (14<tokJ k (i+2) (n+2))%Z.
Proof.
 intros K B A T Tg R Z E L C.
 pose proof (exact_ready k y b v i n G K B A ltac:(lia) R Z E L) as Ok.
 pose proof (plan_spaceW k y b v n B A ltac:(lia)) as Sp.
 pose proof (plan_length k y v) as D.
 pose proof (last_count k y b v n B A) as Last.
 destruct (plan_head k y b v B A) as (tl & P). rewrite P in *. rewrite Tg in *.
 set (m:=firstCount k y b v) in *.
 cbn [length] in D. destruct Sp as (V & W).
 destruct (one_tight k i n G m p tl K ltac:(lia) E C Ok) as ((M & Pp & Bt & T14) & El & X & Yc & Rn).
 cbn [trlO]. rewrite El.
 replace (m+3) with (n+2) in * by lia.
 pose proof (baseT k (Z.to_N (Z.of_N G-4*((tokJ k (i+2) (n+2)-14)/3)-12)) n m p _ M T Pp Bt) as H.
 pose proof (trail_extendT k _ n tl K _ _ _ _ H W X Yc Rn) as Q.
 cbn [trlN] in Last. rewrite Last in Q. replace (1+length tl) with (S v) in Q by lia. exact (conj Q T14).
Qed.
