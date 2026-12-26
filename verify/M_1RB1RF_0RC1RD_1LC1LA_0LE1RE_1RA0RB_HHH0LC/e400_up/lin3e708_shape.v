From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s lin3e94_trunc lin3e708_power lin3e708_lean.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive emitted k G n m : obL -> Prop :=
| long_unit g xs :
 broad k g -> rN g=1 -> Forall (broad k) xs -> length xs+1+m=n ->
 emitted k G n m (OFull (g,xs++[G]))
| short_unit p t g xs :
 P0K k<=p<PK k -> broad k (t-2)%N -> broad k g -> rN g=1 ->
 Forall (broad k) xs -> length xs+2+m=n ->
 emitted k G n m (OLean p (PK k-p-1) t g (xs++[G])).
Lemma markers_paid k i n j u :
 3<=k -> 2<=j -> j+u<=n+2 -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 Forall (broad k) (map (mark k i) (seq j u)).
Proof.
 intros K J B E C. apply Forall_forall. intros g H. apply in_map_iff in H as (t & <- & A).
 apply in_seq in A. unfold expOK in E.
 pose proof (tokJ_anti k i t (n+1) ltac:(lia) ltac:(lia) ltac:(lia)).
 apply (proj1 (mark_price k i t K ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia))).
Qed.
Lemma split_gaps k i n G m :
 m+2<=n ->
 nth (S m) (GsT k i n G) 0%N=mark k i (m+3) /\
 skipn (S (S m)) (GsT k i n G)=map (mark k i) (seq (m+4) (n-(m+2)))++[G].
Proof.
 intro H. unfold GsT. split.
 - rewrite app_nth1 by (rewrite length_map,length_seq;lia).
   rewrite (nth_indep _ 0%N (mark k i 0)) by (rewrite length_map,length_seq;lia).
   change (nth (S m) (map (mark k i) (seq 2 n)) (mark k i 0)=mark k i (m+3)).
   rewrite map_nth,seq_nth by lia. f_equal. lia.
 - rewrite skipn_app,length_map,length_seq,skipn_map,skipn_seq94.
   replace (S (S m)-n) with 0 by lia. replace (2+S (S m)) with (m+4) by lia.
   replace (S (S m)) with (m+2) by lia. reflexivity.
Qed.
Definition emit k i n G m (tag:option nat) :=
 match tag with
 | None=>OFull (objT k i n m G)
 | Some p=>leanT k i n m p G
 end.
Theorem one_emitted k i n G m tag ms :
 3<=k -> m+2<=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,tag)::ms) ->
 emitted k G n m (emit k i n G m tag) /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T.
 assert (V:expOK i (m+3)) by (unfold expOK in *;lia).
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 destruct tag as [p|];cbn [trlOK] in T.
 - destruct T as (M & _ & H & U & B & Lo & Hi & _ & Next).
   split;[|split;[unfold expOK in *;lia|auto]].
   assert (P:1<=p) by (unfold hK in H;destruct (Nat.odd k);lia).
   assert (A:(14<tokJ k (i+2) (m+3)<capK k)%Z).
   { split.
     - pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia.
     - eapply Z.le_lt_trans;[exact Hi|]. apply small_lean;lia. }
   destruct (lean_token k (i+2) (m+3) K ltac:(lia) Y A) as (Price & W & _).
   pose proof (lean_floor _ _ _ _ P Price Hi) as Floor.
   destruct (lean_price k i (m+3) K ltac:(lia) V A) as (D & R).
   unfold emit,leanT. cbv zeta. destruct (split_gaps k i n G m N) as (J & Z).
   rewrite J,Z. apply short_unit;[lia| |exact D|exact R| |].
   + unfold mark in W. rewrite Z2N.inj_sub in W by lia. exact W.
   + apply markers_paid with (n:=n);try assumption;lia.
   + rewrite length_map,length_seq. lia.
 - destruct T as (M & B & A & Next). split;[|split;[unfold expOK in *;lia|auto]].
   replace (m+3) with (S (m+2)) in Y,A by lia.
   destruct (full_price k (i+2) (m+2) K ltac:(lia) Y B A) as (D & R).
   unfold emit,objT. replace (m+3) with (S (m+2)) by lia.
   apply long_unit;[exact D|exact R| |].
   + apply markers_paid with (n:=n);try assumption;lia.
   + rewrite length_map,length_seq. lia.
Qed.
