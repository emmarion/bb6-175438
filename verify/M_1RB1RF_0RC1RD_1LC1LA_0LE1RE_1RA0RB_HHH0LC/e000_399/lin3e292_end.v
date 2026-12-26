From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_frz lin3e107_cfold lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e292_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition waitDb z := (32*z+72)%nat.
Definition extent (o:bool) z := if o then (3+z)%nat else (2+z)%nat.
Definition exitValue (o:bool) z J :=
 (if o then 64*J+152 else 16*J+16)-Z.of_nat (waitDb z).
Definition exitDb (o:bool) z J : sst :=
 (if o then KV else K1, headAt o,extent o z,exitValue o z J).
Lemma train_lower q p I :
 scales4 q p -> p4 q<=3*I ->
 bres (trv p I)=2%nat /\ p4 (p+q)<=4*trv p I.
Proof.
 intros S0a L. destruct (wake_space _ _ S0a) as (_ & D & _).
 pose proof (trv_formula p I) as E.
 assert (G:4<=p4 p) by (pose proof (scale_square p (proj1 S0a));nia).
 split;[destruct p;[destruct S0a;lia|apply bres_trv]|]. rewrite p4plus.
 assert (A:p4 p*p4 q<=p4 p*(3*I)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:p4 p*(64*p4 p)<=p4 p*p4 q) by (apply Z.mul_le_mono_nonneg_l;lia).
 ring_simplify in A. ring_simplify in C. ring_simplify in E. lia.
Qed.
Lemma finish_guard o z J :
 (20<=z)%nat -> bres J=2%nat -> p4 z<=4*J ->
 vend (lane o z J) false (N.of_nat (waitDb z))=Some (exitDb o z J) /\
 12*Z.of_nat (extent o z)<=exitValue o z J.
Proof.
 intros Z0 M A.
 pose proof (p4_lin z ltac:(lia)) as B. rewrite <-p4_eq in B.
 pose proof (lval_at o z J) as L.
 split.
 - unfold lane,vend. cbv zeta. rewrite M.
   replace (Z.of_N (N.of_nat (waitDb z))) with (Z.of_nat (waitDb z)) by lia.
   destruct o;cbn [tag Nat.even Nat.odd];unfold waitDb.
   all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
     rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;reflexivity.
 - unfold extent,exitValue,waitDb;destruct o;lia.
Qed.
Theorem train_exit o q p I :
 let z:=(p+q)%nat in
 scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 StepOKC (lane o q I) (fbehind p (waitDb z)) (length (fbL p (waitDb z)))
     (exitDb o z (trv p I)) /\
 12*Z.of_nat (extent o z)<=exitValue o z (trv p I).
Proof.
 intros z H L C.
 pose proof (vtrainC_ok _ _ _ (train_after o q p I H L C)) as R. rewrite dts_dtsN in R.
 destruct (train_lower _ _ _ H L) as (B & A).
 destruct (finish_guard o z _ ltac:(unfold z;destruct H;lia) B A) as (V & T).
 split;[|exact T]. pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
