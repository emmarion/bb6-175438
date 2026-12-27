From Coq Require Import Arith Lia ZArith NArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma enough_gap A p x og d :
 1000000<=A -> 0<=p<=A -> x<=5*A -> og<=1024*(A*A) ->
 0<=d+(4*(2*(p+1)+2)+8) ->
 let F:=1024*(A*A) in
 let CD:=22*F^2-120*(2*p+3+3)*(F+1)-127 in
 let M:=3*((128*A+1)*x+og-3-d)+2*F+12*(2*p+3)+55 in
 CD-30*F*d+5*M+60<=15*(64*(65536*A^4)).
Proof.
 intros H P X B D F C M.
 assert (AA:A<=A*A) by nia.
 assert (L:(128*A+1)*x<=(128*A+1)*(5*A)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (G:M<=8000*(A*A)) by (unfold M,F;nia).
 assert (V:0<=F) by (unfold F;lia).
 assert (W:C<=22*F^2) by (unfold C;nia).
 assert (U:-30*F*d<=30*F*F).
 { replace (-30*F*d) with (30*F*(-d)) by ring. apply Z.mul_le_mono_nonneg_l;unfold F;lia. }
 assert (Y:A*A<=F*F) by (unfold F;(clear - AA C D F H P U V W; nia)).
 replace (15*(64*(65536*A^4))) with (60*(F*F)) by (unfold F;ring).
 assert (E:F=1024*(A*A)) by reflexivity. assert (K:1024*F<=F*F) by (apply Z.mul_le_mono_nonneg_r;[exact V|clear - E AA H;lia]).
 clear - E K G U W AA H. lia.
Qed.
