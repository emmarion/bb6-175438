From L3 Require lin3e508_dist lin3e510_size lin3e511_scale lin3e516_credit lin3e522_width lin3e534_size lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e508_dist lin3e510_size lin3e511_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_width lin3e516_credit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e534_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition fitPrice ka t r w :=
 (12<=t<=ka /\ t<=r /\ r<=36*ka)%nat /\
 240*Z.of_nat r<=p4 t /\ (15|w) /\ (p4 t|w) /\
 32285<=32285+87*w /\ 32*(32285+87*w)<=p4 r /\
 160000<=160000+30*w /\ 32*(160000+30*w)<=p4 r.
Lemma fit_early ka d j :
 (60<=ka)%nat -> (2<=d /\ j<=d)%nat -> (spanT d<ka+12)%nat ->
 fitPrice ka (spanT d-12) (arc d j) (crossAge d j).
Proof.
 intros K J D.
 destruct (pair_shape d j) as [U [v V]].
 assert (H:(36<=spanT d)%nat) by (unfold spanT;lia).
 split.
 - unfold arc,ageWidth,reach_width,widthR,spanT in *. lia.
 - split.
   + set (m:=(spanT d-12)%nat).
     pose proof (room_t (m-2) ltac:(unfold m;lia)).
     replace m with (S (S (m-2))) at 1 by (unfold m;lia). rewrite !quad_step.
     unfold m,arc,ageWidth,reach_width,widthR,spanT in *. lia.
   + split;[exact U|]. split;[|exact (parts d j)].
     exists (v*p4 12). rewrite V. replace (spanT d) with ((spanT d-12)+12)%nat at 1 by lia.
     rewrite quad_plus. ring.
Qed.
Lemma fit_fixed ka : (60<=ka)%nat -> fitPrice ka 12 12 0.
Proof.
 intro K. unfold fitPrice. change (p4 12) with 16777216. repeat split;try lia;exists 0;ring.
Qed.
