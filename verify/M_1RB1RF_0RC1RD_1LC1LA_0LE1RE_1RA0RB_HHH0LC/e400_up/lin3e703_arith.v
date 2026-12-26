From Coq Require Import ZArith Lia.
From L3 Require Import lin3e134_tok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma token_fifth A u z :
 1024<=A -> 0<=u<=A -> 0<=z ->
 let Y:=5*z+2 in 8*Y<A<=10*Y ->
 272*(A*A*A*A)+6<=TA A u z<320*(A*A*A*A)+6-100*A.
Proof.
 intros P U Z Y [L H]. unfold TA. fold Y.
 assert (B:1024*A<=A*A) by nia.
 assert (C:1048576*A<=A*A*A) by (apply ar_c;assumption).
 assert (D:16*(A*Y)<=A*A*Y) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;unfold Y in *;nia).
 assert (E:16*Y<=A*Y) by (apply Z.mul_le_mono_nonneg_r;unfold Y;lia).
 assert (I:A*A*A<=10*(A*A*Y)).
 { replace (10*(A*A*Y)) with (A*A*(10*Y)) by ring. apply Z.mul_le_mono_nonneg_l;nia. }
 assert (J:A*A*Y<=A*A*A) by (apply Z.mul_le_mono_nonneg_l;nia).
 assert (V:8*(A*A*A*(4*A-15*Y))>=A*A*A*(17*A+15))
   by (rewrite Z.mul_assoc,(Z.mul_comm 8),<-Z.mul_assoc;apply Z.le_ge,Z.mul_le_mono_nonneg_l;nia).
 assert (W:2*(A*A*A*(4*A-15*Y))<=A*A*A*(5*A))
   by (rewrite Z.mul_assoc,(Z.mul_comm 2),<-Z.mul_assoc;apply Z.mul_le_mono_nonneg_l;nia).
 replace (A*A*A*(17*A+15)) with (17*(A*A*A*A)+15*(A*A*A)) in V by ring.
 replace (A*A*A*(5*A)) with (5*(A*A*A*A)) in W by ring.
 set (c4:=A*A*A*A) in *. set (c3:=A*A*A) in *. set (q:=A*A*Y) in *. set (w:=A*Y) in *.
 set (e:=c3*(4*A-15*Y)) in *. unfold Y in L,H,E. lia.
Qed.
