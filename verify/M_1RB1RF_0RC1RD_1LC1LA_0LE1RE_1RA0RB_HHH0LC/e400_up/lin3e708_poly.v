From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e134_tok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem full_room A u z :
 let Y:=5*z+2 in
 1024<=A -> 0<=u<=A -> 0<=z -> Y<=A -> 4*A<=15*Y ->
 3*(A*A)<=14-TA A u z<=3072*(A*A*A*A).
Proof.
 intros Y P U Z L H.
 assert (D:1024*A<=A*A) by nia.
 assert (B:4*(A*A)<=15*(A*Y)) by nia.
 assert (C:1024*(A*Y)<=A*A*Y).
 { rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;unfold Y in *;lia. }
 assert (G:1024*(A*A)<=A*A*A) by nia.
 assert (J:1024*(A*A*A)<=A*A*A*A).
 { replace (1024*(A*A*A)) with (A*A*(1024*A)) by ring.
   rewrite <- (Z.mul_assoc (A*A) A A). apply Z.mul_le_mono_nonneg_l;nia. }
 assert (N:A*A*Y<=A*A*A) by (apply Z.mul_le_mono_nonneg_l;nia).
 assert (E:A*A*A*(-11*A)<=A*A*A*(4*A-15*Y)<=0).
 { split;[apply Z.mul_le_mono_nonneg_l|apply Z.mul_nonneg_nonpos];lia. }
 replace (A*A*A*(-11*A)) with (-11*(A*A*A*A)) in E by ring.
 unfold TA. fold Y. unfold Y in L. lia.
Qed.
Lemma lean_room A u z :
 let Y:=5*z+2 in
 1024<=A -> 0<=u<=A -> 0<=z ->
 A<=5*Y -> 15*Y<4*A ->
 64*(A*A)<=TA A u z-2.
Proof.
 intros Y P U Z C D.
 pose proof (proj1 (ar_lean A u z P U Z C ltac:(unfold Y in *;lia))) as B.
 fold Y in B.
 assert (G:A*A<=A*A*A) by nia.
 assert (L:A*A*A*1<=A*A*A*(4*A-15*Y)) by (apply Z.mul_le_mono_nonneg_l;nia).
 pose proof (ar_AA A P). lia.
Qed.
