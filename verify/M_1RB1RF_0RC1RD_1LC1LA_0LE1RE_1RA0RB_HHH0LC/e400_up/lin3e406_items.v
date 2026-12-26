From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e130_cy lin3e105_skel lin3e123_tg lin3e123_chk lin3e405_last lin3e406_span lin3e342_fold lin3e123_data.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition can_count x :=
 match x with
 | JOc (OBb p _ _ _) => ((11<=?p) && (p<=?2009427))%N
 | _=>true
 end.
Definition item_part x :=
 match x with
 | JMc r _ _ =>6+Z.of_nat r
 | JOc (OAb ss r _ _) =>seg_part ss+15+Z.of_nat r
 | JOc (OBb p r _ _) =>frozen_part p+Z.of_nat r
 | JOc (OTb ss r _ _) =>seg_part ss+14+Z.of_nat r
 end.
Lemma item_mod x i : can_count x=true -> inItB i (toIt x) ->
 Z.of_nat (ilen1 i) mod 4=item_part x mod 4.
Proof.
 destruct x as [[ss r a b|q r a b|ss r a b]|r a b],i as [[gs g|j g|gs g]|g];
   intros T I0;try contradiction;cbn [item_part ilen1 olen1];
   try (destruct I0 as [X [E _]];unfold rN in E).
 - pose proof (seg_mod _ _ X). lia.
 - subst j. apply andb_prop in T as [A B]. apply N.leb_le in A,B.
   rewrite frozen_mod by lia. lia.
 - pose proof (seg_mod _ _ X). lia.
 - unfold rN in X. lia.
Qed.
Fixpoint item_sum xs :=
 match xs with [] => 0 | x::t => item_part x+item_sum t end.
Lemma items_mod xs its : forallb can_count xs=true -> Forall2 inItB its (map toIt xs) ->
 Z.of_nat (ilen its) mod 4=item_sum xs mod 4.
Proof.
 revert its. induction xs as [|x xs IH];intros its T A;inversion A;subst.
 - reflexivity.
 - apply andb_prop in T as [U V]. cbn [ilen item_sum].
   match goal with
   | M:inItB _ _, F:Forall2 _ _ _ |- _ =>
     pose proof (item_mod _ _ U M);pose proof (IH _ V F)
   end. lia.
Qed.
Definition mark xs ss := (item_sum xs+seg_part ss+15) mod 4.
Lemma span_mod xs ss its gs :
 forallb can_count xs=true -> Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) ->
 span_to_Dd its gs mod 4=mark xs ss.
Proof.
 intros T A B. pose proof (items_mod _ _ T A). pose proof (seg_mod _ _ B).
 unfold mark,span_to_Dd. lia.
Qed.
Lemma count5_ok : forallb can_count (aligned 0)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma end_mark : mark (aligned 0) r5_ss=3.
Proof. vm_compute. reflexivity. Qed.
