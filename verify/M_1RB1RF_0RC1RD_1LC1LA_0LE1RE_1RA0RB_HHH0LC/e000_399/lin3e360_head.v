From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e205_arrival lin3e208_gaps lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e197_turn lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e360_lower lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma offset_upper ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (c<=4)%nat ->
 offsetE ka i c<=4000*p4 (P0K ka).
Proof.
 intros H J C.
 assert (A:Z.of_nat (Z.to_nat (startCost ka))=startCost ka).
 { unfold startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat (Z.to_nat (startCost ka))<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train ka i _ c H J C U) as G.
 unfold offsetE. rewrite fourS in G. lia.
Qed.
Lemma leading_diff ka i a :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (i+2=i0K ka+a)%nat ->
 480000*p4 (P0K ka) - 90*pZ ka - 210 <=
 15*(arriveV ka i+p4 (S (baseE ka)))-bA15 ka a.
Proof.
 intros H J I. pose proof (cost_lead ka i a H J I) as L.
 pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (A:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact H. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 pose proof (four_pos (P0K ka)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (P0K ka)) ltac:(lia) L) as T.
 unfold bA15. rewrite A,V. ring_simplify in T. ring_simplify. lia.
Qed.
Definition creditA ka i a c := sentE ka i c-2-roomK ka a-bA15 ka a/15.
Theorem first_paid ka nn i a c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (i+2=i0K ka+a)%nat ->
 fitsK ka nn -> (a+2<=nn)%nat -> (c<=4)%nat ->
 25000*p4 (P0K ka)<=creditA ka i a c.
Proof.
 intros H J I F A C.
 pose proof (leading_diff _ _ _ H J I) as B.
 pose proof (offset_upper _ _ _ H J C).
 pose proof (low_room ka nn a H F A) as R. rewrite fourS in R.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold creditA,sentE. unfold baseE,pZ in *. lia.
Qed.
