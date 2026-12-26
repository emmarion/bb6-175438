From L3 Require lin3e508_dist lin3e510_size lin3e511_scale lin3e516_credit lin3e522_width lin3e538_size lin3e567_size lin3e575_fit lin3e93_sweep.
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
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e538_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_size lin3e575_fit lin3e93_sweep.
Local Open Scope Z_scope.
Definition crossing4 d b j :=
 walkScale d b j+4*walkScale (d+4) (b+2) j.
Definition span4 d b j := (walkWidth (d+4) (b+2) j+4)%nat.
Lemma crossing_shape d b j :
 (15|crossing4 d b j) /\ (p4 (localSpan d)|crossing4 d b j).
Proof.
 destruct (walk_shape d b j) as [A B]. destruct (walk_shape (d+4) (b+2) j) as [C D].
 unfold crossing4. split;apply Z.divide_add_r;try assumption;apply Z.divide_mul_r;try assumption.
 eapply Z.divide_trans;[|exact D]. unfold localSpan.
 replace (16+8*(d+4))%nat with (16+8*d+32)%nat by lia.
 rewrite (quad_plus _ 32). apply Z.divide_factor_l.
Qed.
Lemma crossing_size d b j :
 1<=crossing4 d b j /\
 32*(323285+87*crossing4 d b j)<=p4 (span4 d b j) /\
 32*(1600000+30*crossing4 d b j)<=p4 (span4 d b j).
Proof.
 destruct (walk_size d b j) as [L U]. destruct (walk_size (d+4) (b+2) j) as [A B].
 pose proof (quad_le (walkWidth d b j) (walkWidth (d+4) (b+2) j)
   ltac:(unfold walkWidth,width4,ageWidth,reach_width,widthR,spanT;lia)) as C.
 pose proof (quad_le 12 (walkWidth (d+4) (b+2) j) ltac:(unfold walkWidth,width4;lia)) as E.
 change (p4 12) with 16777216 in E.
 unfold crossing4,span4. rewrite quad_plus. change (p4 4) with 256. lia.
Qed.
Lemma fit_crossing k d b j :
 (60<=k -> 8<=d -> b<=d -> 4*j<=d -> localSpan d<k+14 ->
 frozenFit k (localSpan d-14) (span4 d b j) (crossing4 d b j))%nat.
Proof.
 intros K D B J T. pose proof (crossing_size d b j) as (L & A & C).
 destruct (crossing_shape d b j) as [M [v V]].
 set (t:=(localSpan d-14)%nat).
 split.
 - unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,spanT,t,localSpan in *;lia.
 - split.
   + pose proof (room_t (t-3) ltac:(unfold t,localSpan;lia)).
     replace t with (S (S (S (t-3)))) at 1 by (unfold t,localSpan;lia). rewrite !quad_step.
     unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,spanT,t,localSpan in *;lia.
   + split;[exact M|]. split;[|lia].
     exists (v*p4 14). rewrite V.
     replace (localSpan d) with (t+14)%nat at 1 by (unfold t,localSpan;lia).
     rewrite quad_plus. ring.
Qed.
