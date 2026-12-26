From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_blocks lin3e221_place lin3e221_full lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e326_tokens lin3e37_lean lin3e220_choice lin3e326_convert lin3e448_cross lin3e449_law lin3e450_end lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_change ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> sufficient ka (countM ka i (2+t)) ->
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 TrL ka a t (N.of_nat (countM ka i (2+t)+3)) [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E S.
 destruct (frozen_runs ka i t w R) as [Rt H].
 exists Rt. split;[exact H|]. unfold after_wide. rewrite H.
 pose proof (proj2 (enable_down ka i t (t+1) K E ltac:(lia))) as C.
 assert (V1:valOKh ka i (t+1)) by (unfold valOKh in *;lia).
 set (m:=countM ka i (2+t)).
 pose proof (truncated_walk ka nn a t (N.of_nat (m+3)) Rt l K F A T) as L.
 cbv zeta in L. rewrite <-I in L.
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in L by lia.
 exact (L V1 C).
Qed.
Theorem wide_truncated ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> wide_band ka i (2+t) ->
 arrival_data ka i t -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 let g:=N.of_nat (countM ka i (2+t)+3) in
 (L6K ka<=g)%N /\ (p4 (upperP ka)<=Z.of_nat (residueM ka i (2+t) w))%Z /\
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 before_merge ka i t w l (den R 0inf) -[tm]->+ after_wide ka i t w l (den R 0inf) /\
 TrL ka a t g [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E B D W g.
 destruct (wide_overflow ka i t w l (den R 0inf) K V B D W) as (_ & Pay & S & P).
 destruct (wide_change ka nn a i t w l R K F A I T V E S) as (Rt & H & End).
 split;[exact (ample_trail _ _ K S)|]. split;[exact Pay|].
 exists Rt. exact (conj H (conj P End)).
Qed.
