From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e238_guard lin3e238_cross lin3e239_band lin3e239_edge lin3e240_guard lin3e240_size lin3e241_size lin3e242_limit lin3e242_fall lin3e221_loop lin3e213_train lin3e213_contact lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e246_mass lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma credit_upper q p D B : scales4 q p -> within4 q (value q D) ->
 Z.of_nat B<=p4 q -> credit4 q p D B<=10*p4 (finalSize q p).
Proof.
 intros S0a W C.
 pose proof (proj2 (ending_bounds _ _ _ S0a W)) as T.
 pose proof (frozen_cells p (proj1 S0a)) as U.
 pose proof (proj1 (proj2 (wake_space q p S0a))) as V.
 pose proof (compare_p4 (S q) (finalSize q p) ltac:(unfold finalSize;lia)) as G.
 rewrite fourS in G. unfold credit4. rewrite fourS. lia.
Qed.
Theorem returned_upper n r h :
 let ka:=level n in let q:=even4 ka in let p:=depositSize n in
 allows3 ka r -> 2*Z.of_nat h<=p4 q ->
 credit4 q p (debt4 ka r h) (mass4 ka r h)<=10*p4 (odd4 n).
Proof.
 intros ka q p F B.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (fourth_scale n) as S0a. fold ka q p in S0a.
 destruct (band4 _ _ _ K F B) as (T & U).
 apply credit_upper;[exact S0a| |exact (small_mass _ _ _ K F B)].
 apply wake_band;[unfold scales4 in S0a;lia|exact T|exact U].
Qed.
