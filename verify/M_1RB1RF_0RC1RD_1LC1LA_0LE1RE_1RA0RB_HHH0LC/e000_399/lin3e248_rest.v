Local Open Scope nat_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e238_guard lin3e238_cross lin3e239_band lin3e240_guard lin3e240_size lin3e242_limit lin3e242_fall lin3e221_loop lin3e213_train lin3e213_contact lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma rest_spend n r h g g' :
 let ka:=level n in let q:=even4 ka in let p:=depositSize n in
 allows3 ka r -> 2*Z.of_nat h<=p4 q ->
 Z.of_nat g'=rest4 q p (debt4 ka r h) g -> (g'<=g)%nat.
Proof.
 intros ka q p F B E.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (fourth_scale n) as S0a. fold ka q p in S0a.
 destruct (band4 _ _ _ K F B) as (T & U).
 assert (W:within4 q (value q (debt4 ka r h))) by
    (apply wake_band;[unfold scales4 in S0a;lia|exact T|exact U]).
 pose proof (proj1 (ending_bounds _ _ _ S0a W)).
 pose proof (four_pos (S (finalSize q p))). unfold rest4,gdead in E. lia.
Qed.
