From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e130_cy lin3e123_tg lin3e123_chk lin3e93_sweep lin3e395_pieces.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition segment_check (p:N) j :=
 match j with
 | GBm _ _ b => b <=? 2*Z.of_N p
 | DBt q n => (q+n<=?p)%N
 end.
Lemma segments_size p ss gs :
 (5<=N.to_nat p)%nat -> forallb (segment_check p) ss=true ->
 segsOK gs (map toSeg ss) ->
 Z.of_nat (tlenN gs)<=4*Z.of_nat (length ss)*p4 (N.to_nat p).
Proof.
 intro H. revert gs. induction ss as [|[r a b|q n] t IH];intros gs Test S0.
 - change (gs=[]) in S0. subst gs. cbn [tlenN length]. lia.
 - apply andb_prop in Test as [B C]. change (b<=?2*Z.of_N p=true) in B.
   apply Z.leb_le in B. destruct S0 as (g & xs & -> & G & X).
   pose proof (gap_size (N.to_nat p) g r a b ltac:(lia) G).
   specialize (IH xs C X). cbn [tlenN length]. rewrite Nat2Z.inj_succ.
   pose proof (linear_p4 _ H). rewrite !Nat2Z.inj_add. nia.
 - apply andb_prop in Test as [B C]. change ((q+n<=?p)%N=true) in B.
   apply N.leb_le in B. destruct S0 as (xs & -> & X).
   pose proof (train_size _ (N.to_nat q) (N.to_nat n) H ltac:(lia)).
   specialize (IH xs C X). rewrite tlen_join,Nat2Z.inj_add.
   cbn [length]. rewrite Nat2Z.inj_succ. nia.
Qed.
Definition item_check (p:N) x :=
 match x with
 | JMc _ _ b => b<=?2*Z.of_N p
 | JOc (OBb q _ _ b) => (q<=?p)%N && (b<=?2*Z.of_N p)
 | JOc (OAb s _ _ b) | JOc (OTb s _ _ b) =>
      forallb (segment_check p) s && (b<=?2*Z.of_N p)
 end.
Definition weight_item (x:itb) :=
 match x with
 | JOc (OAb s _ _ _) | JOc (OTb s _ _ _) => 4*Z.of_nat (length s)+32
 | _=>32
 end.
Lemma item_size p x i :
 (5<=N.to_nat p)%nat -> item_check p x=true -> inItB i (toIt x) ->
 Z.of_nat (ilen1 i)<=weight_item x*p4 (N.to_nat p).
Proof.
 intros H. pose proof (linear_p4 _ H) as L.
 destruct x as [[ss r a b|q r a b|ss r a b]|r a b],i as [[gs g|j g|gs g]|g];
   intros T I0;try contradiction;
   cbn [weight_item ilen1 olen1];
   try (apply andb_prop in T as [A T];destruct I0 as [X I0]);
   apply Z.leb_le in T;
   pose proof (gap_size (N.to_nat p) g r a b ltac:(lia) I0) as G.
 - pose proof (segments_size _ _ _ H A X). rewrite !Nat2Z.inj_add. nia.
 - subst j. apply N.leb_le in A. apply frozen_size;lia.
 - pose proof (segments_size _ _ _ H A X). rewrite !Nat2Z.inj_add. nia.
 - lia.
Qed.
Fixpoint weights xs :=
 match xs with []=>0 | x::t=>weight_item x + weights t end.
Lemma items_size p xs its :
 (5<=N.to_nat p)%nat -> forallb (item_check p) xs=true ->
 Forall2 inItB its (map toIt xs) ->
 Z.of_nat (ilen its)<=weights xs*p4 (N.to_nat p).
Proof.
 intro H. revert its. induction xs as [|x xs IH];intros its T A;inversion A;subst.
 - reflexivity.
 - apply andb_prop in T as [J K]. cbn [weights ilen].
   rewrite Nat2Z.inj_add,Z.mul_add_distr_r. apply Z.add_le_mono.
   + apply item_size;assumption.
   + apply IH;assumption.
Qed.
