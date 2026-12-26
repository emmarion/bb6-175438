From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma old_classes ds e : TowD (ds++[e]) -> TowD ds.
Proof.
 induction ds as [|d ds IH];[intro;exact I|].
 intros (D & C & U). split;[exact D|]. split;[destruct ds;[exact I|exact C]|exact (IH U)].
Qed.
Lemma spare_class ds ss e :
 length ds=length ss -> TInv ds ss ->
 TInv (ds++[e]) ss /\ zoneT (ds++[e]) ss []=zoneT ds ss [].
Proof.
 revert ss. induction ds as [|d ds IH];intros [|s t] L H;try discriminate.
 - split;[exact I|reflexivity].
 - injection L as L. destruct H as (D & C & U).
   destruct (IH t L U) as [M Z0]. split.
   + split;[exact D|]. split;[|exact M].
     destruct ds as [|f ds];[destruct t;[exact I|discriminate]|exact C].
   + cbn [app zoneT]. rewrite Z0. reflexivity.
Qed.
