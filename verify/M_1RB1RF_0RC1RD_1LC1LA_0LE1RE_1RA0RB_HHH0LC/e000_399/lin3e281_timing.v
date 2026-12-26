From L3 Require lin3e263_age lin3e263_rule lin3e263_scheme lin3e277_rows lin3e281_clear.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_scheme lin3e263_rule lin3e277_rows lin3e281_clear.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma time_moves mode Q :
 fullAt Q=true -> fullAt (upperTime mode Q)=true ->
 upperTime mode (Q+1)=upperTime mode Q+1.
Proof.
 unfold fullAt. rewrite !Nat.eqb_eq. intros H U. apply next_full;[exact H|].
 destruct (le_dec (omitted mode) (Q/4));[assumption|].
 unfold upperTime in U. replace (Q/4-omitted mode) with 0 in U by lia. discriminate.
Qed.
Local Opaque lin3e280_gap.coin empty_row lin3e258_forecast.forecast.
Theorem retained_dates ds ss mode Q top r a :
 timed ds ss mode Q top -> stop_checks ds mode Q r top ->
 timed ds (cleared ds ss r a) mode (Q+1) (empty_top top a).
Proof.
 assert (Aux:forall ds ss mode Q top x r,
   timed ds ss mode Q top -> stop_checks ds mode Q x top ->
   timed ds (cleared ds ss r a) mode (Q+1) (empty_top top a)).
 { clear ds ss mode Q top r. induction ds as [|d ds IH];intros ss mode Q top x r T H;[contradiction|].
   destruct ss as [|s t];[contradiction|].
   destruct T as (A & T). destruct H as (C & _ & B).
   split;[exact (empty_dated _ _ _ _ _ _ A C)|].
   destruct ds as [|f ds].
   - destruct T as (-> & <-). split;[reflexivity|apply empty_fields].
   - cbn [cleared]. rewrite (time_moves _ _ C (proj1 B)).
     exact (IH _ _ _ _ _ _ T B). }
 exact (Aux _ _ _ _ _ r r).
Qed.
