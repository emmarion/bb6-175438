From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma token_res_sum f p A x O E G z :
 f mod 4=0 -> (x+G) mod 4=0 -> O mod 4=2 -> E mod 4=0 ->
 15*(z-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*(128*A*x+E-(G-4))+
 15*((128*A+1)*x+O-3-(128*A*x+E)+(G-4))+5*(2*f+12*p+55) ->
 z mod 4=3.
Proof.
 intros F X U V H.
 assert (E1:f=4*(f/4)) by (pose proof (Z.div_mod f 4 ltac:(lia));lia).
 rewrite E1,Z.mul_add_distr_r,Z.mul_1_l in H.
 pose proof (Z.div_mod (x+G) 4 ltac:(lia)).
 pose proof (Z.div_mod O 4 ltac:(lia)).
 pose proof (Z.div_mod E 4 ltac:(lia)).
 pose proof (Z.div_mod z 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound z 4 ltac:(lia)).
 lia.
Qed.
