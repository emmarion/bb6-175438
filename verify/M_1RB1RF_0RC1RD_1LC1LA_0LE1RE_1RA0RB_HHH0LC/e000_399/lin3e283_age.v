From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Record stamp := Stamp { source : origin; before : nat; lag : nat }.
Definition over z := Stamp (older (source z)) (pred (before z)) (lag z).
Definition lost z := omitted (source z)+match before z with 0=>lag z | _=>0 end.
Definition age z Q := Q/4-lost z.
Lemma age_lower m n s Q : age (Stamp m (S n) s) Q=upperTime m Q.
Proof. unfold age,lost,upperTime. cbn [source before]. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma age_free z Q : fullAt Q=false -> age z (Q+1)=age z Q.
Proof.
 unfold fullAt. rewrite Nat.eqb_neq. intro H.
 unfold age. rewrite <-count_up.
 rewrite (Nat.div_small (clockAt Q+1) 4);[lia|].
 pose proof (Nat.mod_upper_bound Q 4 ltac:(lia)). unfold clockAt in *. lia.
Qed.
Lemma age_full z Q : fullAt Q=true -> lost z<=Q/4 ->
 age z (Q+1)=age z Q+1.
Proof.
 unfold fullAt,age. rewrite Nat.eqb_eq. intros H L. rewrite <-count_up,H.
 change ((3+1)/4) with 1. lia.
Qed.
