From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e292_train lin3e0_fastphi lin3e116_abs lin3e213_train lin3e214_end lin3e240_train lin3e292_end lin3e107_cfold lin3e93_frz lin3e292_choose lin3e233_middle lin3e628_space.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_first_mark o q p I : wide_scales4 q (S p) -> p4 q<=3*I ->
 (o=true -> Nat.even (bres I)=true) ->
 vmk (lane o q I) (6*lin3e0_fastphi.LpF p)=Some (lane o (S q) (marked4 p I)).
Proof.
 intros H A C. destruct (wide_wake_space _ _ H) as (B & D & _).
 destruct H as (P & Q). destruct (bres_spec I) as (_ & _ & R).
 pose proof (lval_at o q I) as W.
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF p)=2*p4 (S p)-2) by (rewrite p4_eq;apply sixLz).
 pose proof (scale_square (S p) P).
 assert (Y:16*Z.of_nat q+24<=2*p4 (S p)-2) by nia.
 unfold lane,vmk,marked4. cbv zeta. rewrite E.
 replace (4*I+6-2*p4 (S p)) with (4*I+4-(2*p4 (S p)-2)) by ring.
 destruct o;cbn [tag] in *;[specialize (C eq_refl)|].
 all:destruct (bres I) as [|[|[|[|b]]]];try lia;try discriminate.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Theorem wide_train_after o q p I :
 wide_scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 vtrain (lane o q I) (dtsN p)=Some (lane o (p+q) (trv p I)).
Proof.
 intros H D C. destruct (wide_wake_space _ _ H) as (A & B & _).
 destruct p as [|[|p]];try (destruct H;lia).
 rewrite dtsN_S. cbn [vtrain]. rewrite (wide_first_mark _ _ _ _ H D C).
 set (J:=marked4 (S p) I).
 assert (M:bres J=2%nat).
 { unfold J,marked4. rewrite p4_eq. apply bres2.
   replace (4*I+6-2*4^Z.of_nat (S (S p))) with (4*I+4-(2*4^Z.of_nat (S (S p))-2)) by ring.
   apply bres_step. }
 assert (T:thr p (lval (headAt o) (S q) J)=true).
 { apply thr_suff. rewrite <-p4_eq. pose proof (lval_at o (S q) J).
   unfold J,marked4 in *. rewrite (fourS (S p)) in *.
   pose proof (four_pos (S p)). lia. }
 assert (K:tag o=K1 \/ tag o=KE) by (destruct o;[left|right];reflexivity).
 unfold lane. rewrite (vtrain_dts (tag o) K (headAt o) p (S q) J M),T.
 replace (S p+S q)%nat with (S (S p)+q)%nat by lia.
 unfold J,marked4. rewrite p4_eq. reflexivity.
Qed.
Lemma wide_train_lower q p I :
 wide_scales4 q p -> p4 q<=3*I ->
 bres (trv p I)=2%nat /\ p4 (p+q)<=4*trv p I.
Proof.
 intros S0a L. destruct (wide_wake_space _ _ S0a) as (_ & D & _).
 pose proof (trv_formula p I) as E.
 assert (G:4<=p4 p) by (pose proof (scale_square p (proj1 S0a));nia).
 split;[destruct p;[destruct S0a;lia|apply bres_trv]|]. rewrite p4plus.
 assert (A:p4 p*p4 q<=p4 p*(3*I)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:p4 p*(64*p4 p)<=p4 p*p4 q) by (apply Z.mul_le_mono_nonneg_l;lia).
 ring_simplify in A. ring_simplify in C. ring_simplify in E. lia.
Qed.
Theorem wide_train_exit o q p I :
 let z:=(p+q)%nat in
 wide_scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 StepOKC (lane o q I) (fbehind p (waitDb z)) (length (fbL p (waitDb z)))
     (exitDb o z (trv p I)) /\
 12*Z.of_nat (extent o z)<=exitValue o z (trv p I).
Proof.
 intros z H L C.
 pose proof (vtrainC_ok _ _ _ (wide_train_after o q p I H L C)) as R. rewrite dts_dtsN in R.
 destruct (wide_train_lower _ _ _ H L) as (B & A).
 destruct (finish_guard o z _ ltac:(unfold z;destruct H;lia) B A) as (V & T).
 split;[|exact T]. pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
Lemma wide_train_ready o q p I :
 wide_separation q p -> lin3e233_middle.middle q I ->
 wide_scales4 (S q) (widthAt o p) /\
 p4 (S q)<=3*creditAt o q p I /\
 (o=true -> Nat.even (bres (creditAt o q p I))=true).
Proof.
 intros S0a M.
 destruct (wide_ranges _ _ _ S0a M) as (A & B & C & D & E & F & H).
 split;[destruct o;destruct (wide_both_scales _ _ S0a) as (_ & J & K);assumption|].
 split;[unfold creditAt;rewrite fourS;destruct o;lia|].
 intros ->. destruct (bres_spec (creditAt true q p I)) as (d & T & L).
 unfold creditAt at 1 in T. cbv beta iota in T.
 destruct (bres (creditAt true q p I)) as [|[|[|[|b]]]];try reflexivity;lia.
Qed.
Theorem wide_after_contact o q p I :
 wide_separation q p -> lin3e233_middle.middle q I ->
 let t:=widthAt o p in let g:=waitDb (heightAt o q p) in
 StepOKC (lane o (S q) (creditAt o q p I)) (fbehind t g) (length (fbL t g)) (resultDb o q p I) /\
 12*Z.of_nat (sizeAt o q p)<=score o q p I.
Proof.
 intros A M. destruct (wide_train_ready o _ _ _ A M) as (H & L & R).
 exact (wide_train_exit o _ _ _ H L R).
Qed.
