From L3 Require lin3e35_hcr lin3e35_kap lin3e508_dist lin3e510_size lin3e511_scale lin3e516_credit lin3e522_width lin3e538_credit lin3e538_size lin3e567_size lin3e93_sweep lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e93_sweep.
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
From L3 Require Import lin3s7_blk lin3e93_sweep.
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
From L3 Require Import lin3e538_credit lin3e567_size lin3e93_sweep.
Local Open Scope Z_scope.
Theorem walk_amount ka d b0 j : (8<=d /\ b0<=d /\ 4*j<=d)%nat ->
 (60<=ka)%nat -> (localSpan d<=ka)%nat ->
 let h:=(ka+walkWidth d b0 j-1)%nat in
 exists x:N, 15*Z.of_N x=walkLow d b0 j+p4 ka*walkHigh d b0 j /\
 4*Z.of_N x+20<p4 h /\ (x mod 16=8)%N /\ okW (lowW x h).
Proof.
 intros J K D h. set (t:=localSpan d). set (r:=walkWidth d b0 j).
 assert (T:(20<=t<=ka)%nat) by (unfold t,localSpan in *;lia).
 destruct (walk_shape d b0 j) as [[a E] [b F]]. fold t in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=25640+64000*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=walkLow d b0 j+p4 ka*walkHigh d b0 j).
 { unfold walkLow,walkHigh,x. rewrite E. ring_simplify. lia. }
 destruct (walk_size d b0 j) as [B U]. fold r in U.
 assert (V:64600<=walkLow d b0 j /\ 32*walkLow d b0 j<=p4 r /\ 320000<=walkHigh d b0 j /\ 32*walkHigh d b0 j<=p4 r).
 { assert (G:33554432<=p4 r).
   { eapply Z.le_trans;[|apply (quad_le 13 r ltac:(unfold r,walkWidth,width4,ageWidth,reach_width,widthR;lia))].
     apply Z.lt_le_incl;reflexivity. }
   unfold walkLow,walkHigh. lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r;lia).
   clear - A H V M. nia.
 - apply (next_credit _ t ka r (walkLow d b0 j));try lia.
   + unfold r,walkWidth,width4,ageWidth,reach_width,widthR,t,spanT,localSpan. lia.
   + exact (walk_room d b0 j J).
   + exists (87*b+p4 (ka-t)*walkHigh d b0 j).
     rewrite X,A. unfold walkLow. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). ring.
   + intros [v N]. unfold walkLow in N. rewrite E in N. ring_simplify in N. lia.
   + exists (walkHigh d b0 j). rewrite X. exact A.
Qed.
