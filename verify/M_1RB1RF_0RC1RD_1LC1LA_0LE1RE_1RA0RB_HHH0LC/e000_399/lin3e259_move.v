From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e41_cyc lin3e255_clock lin3e8_arith lin3e34_tr lin3e38_up lin3e257_gate lin3e257_budget lin3e257_forget lin3e259_origin lin3e258_scale.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma prior_slot d s r :
 hasSpace s ->
 priorN (digit (slot d r s)) (length (rsOf (slot d r s)))=
 priorN (digit s) (length (rsOf s)).
Proof.
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 all:intro H;cbn [slot plS mgS digit rsOf fst];unfold newL;
   rewrite ?removelast_length,trR_length,length_map;unfold priorN;cbn;lia.
Qed.
Lemma prior_scale d r a :
 LvD d -> priorR d (S a) (scaleR d r)=priorR d a r.
Proof. intro D. unfold priorR. rewrite Nat.iter_succ_r,undo_scale by exact D. reflexivity. Qed.
Definition reconstructed d a n r :=
 let x:=originLast d a n r in
 atR d a (priorR d a r,(priorN a n,originG d x,None,None)).
Definition determined d s u :=
 InvLd d s /\ rsOf s<>[] /\
 forall r, Firstd d r (rsOf s) ->
 reconstructed d (digit s) (length (rsOf s)) r=(r,brief s) /\
 incoming d (digit s) (length (rsOf s)) r=u.
Lemma unique_balance d r r' rs :
 rs<>[] -> Firstd d r rs -> Firstd d r' rs -> r=r'.
Proof.
 intros H (_ & _ & A) (_ & _ & B).
 destruct rs;[contradiction|exact (eq_trans A (eq_sym B))].
Qed.
Lemma slot_nonempty d s r :
 rsOf s<>[] -> rsOf (slot d r s)<>[].
Proof.
 destruct s as [[[rs G] [g|]] [b|]];intros H E;
  apply (f_equal (@length Z)) in E;cbn [rsOf slot plS mgS fst] in E;
  unfold newL in E;rewrite ?removelast_length,trR_length,length_map in E;
  destruct rs;first [contradiction|discriminate].
Qed.
Local Opaque originG outR localNext scaleR.
Lemma determined_slot d s u r :
 LvD d -> fixedClass d -> determined d s u ->
 Firstd d r (rsOf s) -> roomR d r (length (rsOf s)) -> hasSpace s ->
 determined d (slot d r s) u.
Proof.
 intros D C (I0 & N & M) F A H.
 destruct (class_next d s r D C I0 F H A) as [Y V].
 pose proof (slot_nonempty d s r N) as T.
 split;[exact Y|]. split;[exact T|].
 intros r' Q. rewrite (unique_balance d r' _ _ T Q V).
 destruct (M r F) as [B E].
 unfold reconstructed,incoming,originLast in B,E |- *.
 rewrite (prior_slot d s r H),(slot_digit d s r H),prior_scale by exact D.
 split;[|exact E].
 unfold atR in B |- *. rewrite Nat.iter_succ,B.
 unfold moveR. cbn [fst snd]. rewrite (slot_next d s r D I0 F H). reflexivity.
Qed.
