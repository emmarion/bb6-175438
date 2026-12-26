From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e261_birth lin3e30_carry lin3e42_fast lin3e214_end lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e297_threshold lin3e38_sz lin3e20_zone lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loose P u : lev :=
 ([(6*lin3e0_fastphi.LpF P)%N],Some (Z.to_N (u-tollL P)),None).
Lemma toll_room P : RegSz P -> tollL P+4100<=8*p4 (S P).
Proof.
 intro R. unfold tollL. rewrite UK_R by exact R.
 change (S P) with (1+P)%nat. rewrite p4plus. change (p4 1) with 4.
 rewrite p4_eq. pose proof (L_A _ R). pose proof (A_big _ R). lia.
Qed.
Lemma reject e u :
 RegA (dP e) -> 0<=dM e -> 0<=u -> u<200*p4 (dP e+dP e) ->
 ~InvLd e (seedRow e u).
Proof.
 intros R N U B [_ [_ [_ H]]].
 pose proof (merge_floor _ _ R N).
 pose proof (proj2 (costs_positive _ (proj1 R))).
 change (MRof (dP e) (dM e)+4<=Z.of_N (Z.to_N (u-tollL (dP e)))) in H. lia.
Qed.
Theorem untracked P u :
 RegA P -> 8*p4 (S P)<u<200*p4 (P+P) ->
 4100<=u-tollL P /\
 (forall X,AscV P X u [] (Z.to_N X) [loose P u]) /\
 (forall e,dP e=P -> 0<=dM e -> ~InvLd e (seedRow e u)).
Proof.
 intros R [L U]. pose proof (toll_room _ (proj1 R)).
 pose proof (four_pos (S P)). split;[lia|]. split.
 - intro X. apply ascV_nil;[pose proof (proj1 (proj1 R));lia|unfold tollL in *;lia|lia].
 - intros e E M. subst P. apply reject;assumption || lia.
Qed.
