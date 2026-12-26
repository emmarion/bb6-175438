From L3 Require lin3e35_hcr lin3e35_kap lin3e508_dist lin3e510_size lin3e511_scale lin3e516_credit lin3e522_turn lin3e522_width lin3e93_sweep lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e511_scale lin3e510_size lin3e516_credit lin3e522_turn lin3e522_width lin3e508_dist lin3e35_hcr lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3s7_blk lin3e93_sweep.
Local Open Scope Z_scope.
Definition creditWidth d := (18+8*d)%nat.
Lemma credit_room d j : (2<=d /\ j<=d)%nat ->
 240*Z.of_nat (ageWidth d j)<=p4 (creditWidth d).
Proof.
 intros J. pose proof (room_t (creditWidth d-1) ltac:(unfold creditWidth;lia)) as H.
 replace (creditWidth d) with (S (creditWidth d-1)) by (unfold creditWidth;lia).
 rewrite quad_step. unfold creditWidth,ageWidth,reach_width,widthR,spanT in *. lia.
Qed.
Theorem credit_amount ka d j : (2<=d /\ j<=d)%nat -> (60<=ka)%nat -> (creditWidth d<=ka)%nat ->
 let h:=ageLength ka d j in
 exists x:N, 15*Z.of_N x=ageSmall d j+p4 ka*ageHigh d j /\
 4*Z.of_N x+20<p4 h /\ (x mod 1024=768)%N /\ okW (lowW x h).
Proof.
 intros J K D h. set (t:=creditWidth d). set (r:=ageWidth d j).
 assert (T:(20<=t<=ka)%nat) by (unfold t,creditWidth in *;lia).
 destruct (stretched_shape d j) as [[a E] [b F]]. replace (spanT d) with (2+t)%nat in F by (unfold t,creditWidth,spanT;lia). rewrite quad_plus in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=2560+6400*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=ageSmall d j+p4 ka*ageHigh d j).
 { unfold ageSmall,ageHigh,x. rewrite E. ring_simplify. lia. }
 destruct (stretched_bound d j) as [B U]. fold r in U.
 assert (V:6400<=ageSmall d j /\ 32*ageSmall d j<=p4 r /\ 32000<=ageHigh d j /\ 32*ageHigh d j<=p4 r).
 { assert (G:2097152<=p4 r).
   { eapply Z.le_trans;[|apply (quad_le 11 r ltac:(unfold r,ageWidth,reach_width,widthR;lia))].
     apply Z.lt_le_incl;reflexivity. }
   unfold ageSmall,ageHigh. lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,ageLength,r;lia).
   clear - A H V M. nia.
 - apply (third_credit _ t ka r (ageSmall d j));try lia.
   + unfold r,ageWidth,reach_width,widthR,t,creditWidth,spanT. lia.
   + exact (credit_room d j J).
   + exists (87*b*p4 2+p4 (ka-t)*ageHigh d j).
     rewrite X,A. unfold ageSmall. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). ring.
   + intros [v N]. unfold ageSmall in N. rewrite E in N. ring_simplify in N. lia.
   + exists (ageHigh d j). rewrite X. exact A.
Qed.
