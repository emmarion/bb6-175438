From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs lin3e240_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tag (o:bool) := if o then K1 else KE.
Definition headAt (o:bool) := if o then [] else [0%nat].
Definition lane o q I : sst := (tag o,headAt o,q,I).
Lemma lval_at o q I : I<=lval (headAt o) q I<=I+3.
Proof.
 destruct (bres_spec I) as (_ & _ & D).
 unfold lval. replace (hv (headAt o)) with 0 by (destruct o;reflexivity). lia.
Qed.
Lemma first_mark o q p I : scales4 q (S p) -> p4 q<=3*I ->
 (o=true -> Nat.even (bres I)=true) ->
 vmk (lane o q I) (6*lin3e0_fastphi.LpF p)=Some (lane o (S q) (marked4 p I)).
Proof.
 intros H A C. destruct (wake_space _ _ H) as (B & D & _).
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
Theorem train_after o q p I :
 scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 vtrain (lane o q I) (dtsN p)=Some (lane o (p+q) (trv p I)).
Proof.
 intros H D C. destruct (wake_space _ _ H) as (A & B & _).
 destruct p as [|[|p]];try (destruct H;lia).
 rewrite dtsN_S. cbn [vtrain]. rewrite (first_mark _ _ _ _ H D C).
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
