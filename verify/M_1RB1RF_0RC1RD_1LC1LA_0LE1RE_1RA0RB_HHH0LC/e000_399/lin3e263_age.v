From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_forget lin3e259_index.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive origin : Type :=
 | established (A below skipped:nat)
 | created.
Definition countAt mode Q :=
 match mode with
 | established a _ _=>markerAt a Q
 | created=>(Q-1)/2
 end.
Definition older mode :=
 match mode with
 | established a (S h) b=>established (a/4) h b
 | _=>created
 end.
Definition omitted mode :=
 match mode with established _ O b=>b | _=>0 end.
Definition upperTime mode Q := Q/4-omitted mode.
Definition active mode Q := match mode with created=>0<Q | _=>True end.
Lemma marker_created Q q :
 0<Q -> countAt created Q+added (clockAt Q) q=countAt created (Q+q).
Proof.
 intro H. pose proof (marker_add 2 Q q) as E.
 unfold markerAt in E. change (2-2) with 0 in E.
 unfold countAt.
 assert (P:forall x,0<x -> (x+1)/2=(x-1)/2+1).
 { intros x L. replace (x+1) with (x-1+1*2) by lia. rewrite Nat.div_add by lia. reflexivity. }
 rewrite !P in E by lia. lia.
Qed.
Lemma marker_step mode Q q :
 active mode Q -> countAt mode Q+added (clockAt Q) q=countAt mode (Q+q).
Proof. destruct mode;[intro;apply marker_add|apply marker_created]. Qed.
Lemma next_free mode Q :
 clockAt Q<3 -> upperTime mode (Q+1)=upperTime mode Q.
Proof.
 intro P. unfold upperTime. rewrite <-count_up.
 rewrite (Nat.div_small (clockAt Q+1) 4 ltac:(lia)). lia.
Qed.
Lemma next_full mode Q :
 clockAt Q=3 -> omitted mode<=Q/4 ->
 upperTime mode (Q+1)=upperTime mode Q+1.
Proof. intros E L. unfold upperTime. rewrite <-count_up,E. change ((3+1)/4) with 1. lia. Qed.
