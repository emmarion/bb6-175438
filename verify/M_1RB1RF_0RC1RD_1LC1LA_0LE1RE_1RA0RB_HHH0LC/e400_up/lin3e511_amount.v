From L3 Require lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_top lin3e511_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma small_upper ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let r:=widthR (spanT d) in let h:=(ka+r-1)%nat in
 exists x:N, 15*Z.of_N x=baseA d j+p4 ka*baseB d j /\
 4*Z.of_N x+4<p4 h /\ (x mod 256=128)%N /\ lin3s7_blk.okW (lin3s7_blk.lowW x h).
Proof.
 intros K J r h. set (t:=spanT d) in *.
 assert (D:(20<=t)%nat) by (unfold t,spanT;lia).
 destruct (weight_shape d j) as [[a E] [b F]]. fold t in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=256+640*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=baseA d j+p4 ka*baseB d j).
 { unfold baseA,baseB,x. rewrite E. ring_simplify. lia. }
 destruct (weight_bound d j J) as [B U]. fold t r in U.
 assert (V:640<=baseA d j /\ 32*baseA d j<=p4 r /\ 3200<=baseB d j /\ 32*baseB d j<=p4 r)
   by (unfold baseA,baseB;lia).
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r,widthR;lia).
   clear - A H V M. nia.
 - apply (upper_credit _ t ka r (baseA d j));try lia.
   + unfold r,widthR. lia.
   + exact (room_t t ltac:(lia)).
   + exists (87*b+p4 (ka-t)*baseB d j).
     rewrite X,A. unfold baseA. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia).
     ring.
   + intros [v N]. unfold baseA in N. lia.
   + exists (baseB d j). rewrite X. exact A.
Qed.
