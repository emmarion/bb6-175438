From BusyCoq Require BB62 Helper.
From L3 Require lin3e50_btrain lin3e51_wake lin3e83_law.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3e51_sweepv lin3e84_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3d24_leftend lin3c3_marker lin3e25_body lin3e112_join lin3e140_dth lin3e140_gap lin3e196_root lin3e196_contact lin3d25_train lin3e196_train lin3e453_pinch lin3e453_spec lin3e453_join lin3e452_place lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition behind_gap m b r :=
 [S0]^^(6*Lp (qS m-1)) *> trainR (lin3e51_wake.dts (qS m-1))
  (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (gd2L m b)) *> r).
Lemma split_zero m b r :
 mk6 *> behind_gap m b r=objsV [dead m b] r.
Proof.
 unfold behind_gap,dead,objsV. cbv zeta. rewrite dts_dtsN,Z_N_nat.
 replace (qS m-1)%nat with (S (shortP m)) by (unfold qS,shortP;lia). reflexivity.
Qed.
Theorem sweep_at m b r s : Nat.odd m=true ->
 ChildAt m b (behind_gap m b r) s -> Swept m b r s.
Proof.
 intros H HC.
  destruct (child_rep m b _ _ H HC) as (W & nf & gf & HR & HG & EC & R).
  pose proof (entry_total _ _ _ _ _ HR HG EC) as EN.
  destruct (train_even m b H W gf HR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf
    r) as (V & G & k & HV & T & EQ).
  exists V,G,k. split; [exact HV|]. split.
  - rewrite EQ, Nat2Z.inj_add, EN. reflexivity.
  - rewrite split_zero in R. exact (progress_evstep_trans _ _ _ _ R T).
Qed.
Theorem sweep_first m b r : Nat.odd m=true -> Fin r ->
 Swept m b r (empty_pinch m b r).
Proof.
 intros H F.
 assert (P:Fin (behind_gap m b r)).
 { unfold behind_gap. apply Fin_pow,Fin_trainR,Fin_app,Fin_pow. exact F. }
 pose proof (pinch_child m b _ H P) as HC.
 exact (sweep_at m b r _ H HC).
Qed.
Theorem sweep_zero m b a t Gx R s : Nat.odd m=true ->
 TailZero m b a t Gx R s ->
 let ka:=(S m+2)%nat in let i:=(i0K ka+(a-2))%nat in
 exists g, 3*Z.of_nat g=14-lin3e83_law.tokJ ka (i+2) 2 /\
 Swept m b (last_side ka g (remaining_side ka i t Gx R)) s.
Proof.
 intros H (g & E & ->) ka i.
 exists g. split;[exact E|]. apply sweep_first;[exact H|].
 unfold last_side,remaining_side.
 apply Fin_app,Fin_pow,Fin_trainR,Fin_app,Fin_pow,Fin_app,Fin_pow,Fin_trailR,Fin_app,Fin_pow,Fin_den.
Qed.
