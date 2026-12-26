From L3 Require lin3e20_zone lin3e41_tow lin3e514_deficit lin3e550_first lin3e555_age lin3e565_seed lin3e570_ready lin3e570_row lin3e572_depth lin3e572_real lin3e573_order lin3e583_block lin3e584_plan lin3e584_row lin3e597_cut lin3e617_path lin3e642_call lin3e642_pay lin3e643_chain lin3e643_named lin3e686_chain lin3e687_row.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e570_row lin3e583_block lin3e584_row lin3e584_plan lin3e642_pay lin3e550_first lin3e597_cut lin3e686_chain lin3e572_depth lin3e570_ready lin3e573_order lin3e643_chain lin3e642_call lin3e572_real lin3e555_age lin3e514_deficit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e643_named lin3e687_row.
Import ListNotations.
From L3 Require Import lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude profile amount firstPrice lin3e565_tail.thirdLength visits_left routePaid.
Fixpoint leaders k z : chain :=
 match z with
 | 0=>[(lin3e572_depth.desc (secondData k 0),lin3e572_depth.base (secondData k 0));
       (lin3e572_depth.desc (thirdData k 0),lin3e572_depth.base (thirdData k 0))]
 | S b=>leaders k b++[(profile k b,amount k b)]
 end.
Definition windowRows k z := leaders k (S z).
Lemma window_length k z : length (windowRows k z)=S (S (S z)).
Proof.
 induction z as [|z IH];[reflexivity|].
 change (length (windowRows k z++[(profile k (S z),amount k (S z))])=S (S (S (S z)))).
 rewrite length_app,IH. cbn [length]. lia.
Qed.
Lemma name_tail ds P f d r e u :
 named (ds++[(d,r)]) P f ->
 ((0<capital d r)%Z -> Pnx (dP d)=dP e /\ childClock d r=rowIn e u /\ (0<capital e u)%Z) ->
 named ((ds++[(d,r)])++[(e,u)]) P f.
Proof.
 induction ds as [|[v w] ds IH] in P,f |- *; intros (A & B & C & L) K.
 - destruct (K C) as (M & N & R).
   exact (conj A (conj B (conj C (conj M (conj N (conj R I)))))).
 - exact (conj A (conj B (conj C (IH _ _ L K)))).
Qed.
Lemma time_tail D d r j : clockAt (D++[(d,r)]) j=clockAt D (thirdDate j).
Proof.
 induction D as [|v D IH];[reflexivity|]. cbn [app clockAt]. rewrite IH. reflexivity.
Qed.
Lemma due_tail D d r j :
 due D (thirdDate j) -> (forall i,i<=j -> routePaid d r i) ->
 due (D++[(d,r)]) j.
Proof.
 induction D as [|[v w] D IH];intros H L.
 - exact (conj L I).
 - cbn [app due]. rewrite time_tail. exact (conj (proj1 H) (IH (proj2 H) L)).
Qed.
Theorem window_ready k z a : k=z+a+7 ->
 named (windowRows k z) (upstairs k) (ageBase k) /\ due (windowRows k z) (visits_left a).
Proof.
 induction z as [|z IH] in a |- *;intro E.
 - exact (conj (frame_named k ltac:(lia)) (full_frame k a ltac:(lia))).
 - destruct (IH (S a) ltac:(lia)) as [N Due].
   destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
   pose proof (funded_links k _ x y (S (S z)) ltac:(lia) X Y ltac:(lia) (le_n _)) as L.
   pose proof (L z ltac:(lia)) as A. pose proof (L (S z) ltac:(lia)) as B.
   unfold fundedPlan in A,B.
   replace (k-6-S z) with (S a) in A,B by lia.
   replace (k-6-S (S z)) with a in B by lia.
   split.
   + apply (name_tail (leaders k z) _ _ (profile k z) (amount k z) (profile k (S z)) (amount k (S z)) N).
     exact (next_name _ _ _ A (ltac:(change (1<=visits_left (S a));pose proof (left_enough (S a));lia))).
   + rewrite last_age in Due.
     exact (due_tail _ _ _ _ Due (link_paid _ _ _ B)).
Qed.
