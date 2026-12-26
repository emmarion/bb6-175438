From L3 Require lin3e20_zone lin3e251_deposit lin3e254_affine lin3e254_loop lin3e254_series lin3e257_budget lin3e257_exit lin3e267_law lin3e271_full lin3e272_bounds lin3e272_lift lin3e273_local lin3e274_fields lin3e274_gap lin3e275_narrow lin3e276_stop lin3e277_rows lin3e289_level lin3e289_lower lin3e39_inst lin3e42_fast lin3e93_sweep.
From L3 Require Import lin3e277_rows lin3e273_local lin3e257_exit lin3e289_level lin3e289_lower.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e272_lift lin3e276_stop lin3e271_full lin3e274_gap lin3e251_deposit lin3e254_affine lin3e254_loop.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e42_fast lin3e254_series lin3e257_budget lin3e274_fields lin3e272_bounds lin3e275_narrow lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque shift4 fourth_out full4 exitR train_cost.
Theorem fourth_tests ka t v b k :
 (3<=ka)%nat -> series4 ka v 3 ->
 (front4 ka+front4 ka+7<=t /\ t+3<=Pnx (front4 ka))%nat ->
 (p4 t<=3*Z.of_nat b)%Z -> (Z.of_nat b<=96*p4 t)%Z ->
 frozenLifts (contactWidth ka) (ka+9) k (lin3e267_law.target ka 1) ->
 payable (fourthD ka k) (shift4 ka 2 v) (brief (full4 ka v b)) /\
 lin3e277_rows.last_test (fourthD ka k) (shift4 ka 2 v) (brief (full4 ka v b)).
Proof.
 intros K H L U V F. split;[exact (paid_fourth ka t v b k K (proj1 L) U H F)|].
 rewrite fourth_fields.
 assert (J:(5<=front4 ka)%nat) by
   (exact (Nat.le_trans 5 976 _ ltac:(clear;lia) (proj1 (proj1 (regA_PL ka 3 K))))).
 destruct (fourth_bounds ka v H) as (_ & _ & _ & _ & E).
 change (5<=front4 ka /\ short_input (front4 ka)
    (exitR (lamT 2) (kapT ka 2) (shift4 ka 2 v) 1)
    (train_cost (front4 ka) v (shift4 ka 1 v)) (savedGap (front4 ka) v b)).
 rewrite E. exact (conj J (conj (proj2 (narrow_fourth ka v K H)) (proj2 (fourth_gap ka t v b K H L U V)))).
Qed.
Local Opaque lin3e287_test.first_input.
Lemma no_top_visit ka w x u y a j e A skip Q top :
 output ka w x u y a j e A skip 1 0 Q top 15=top.
Proof. unfold output. cbn [result_at]. reflexivity. Qed.
