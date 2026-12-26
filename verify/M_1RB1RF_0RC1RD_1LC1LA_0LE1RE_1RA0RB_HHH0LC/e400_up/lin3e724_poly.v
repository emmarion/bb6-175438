From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma token_inputs A p L O E b c x G :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=c -> 4*c<=A -> 0<=x -> 4*x<=A ->
 G=(128*A+1)*b+O-4+4*c-(24*L-9*p-4)-(8*L-3*p-4) ->
 let w:=A*A in
 -64*w<=128*A*x+E-(G-4)<=64*w /\
 0<=(128*A+1)*x+O-3-(128*A*x+E)+(G-4)<=2048*w /\
 0<=2*p+3<=w.
Proof.
 intros A0 U V L0 B D X Y J K T H Eq w.
 assert (1000000*A<=A*A) by nia.
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) X). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Y).
 pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) T). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold w. repeat split;lia.
Qed.
Lemma token_poly w f p r d y G :
 100<=w -> f=1024*w -> 0<=p<=w -> -64*w<=r<=64*w -> 0<=d<=2048*w ->
 16*y=f*f ->
 15*(G-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*r+15*d+5*(2*f+12*p+55) ->
 4*y<=G<=32*y.
Proof.
 intros W F P R D Y H.
 assert (C:0<=f) by lia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ f C W).
 pose proof (Z.mul_le_mono_nonneg_r _ _ f C (proj1 R)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ f C (proj2 R)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (f+1) ltac:(lia) (proj1 P)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (f+1) ltac:(lia) (proj2 P)).
 pose proof (f_equal (fun z=>z*f) F) as E. cbv beta in E.
 split;lia.
Qed.
Lemma token_res f p A x O E G z :
 f mod 4=0 -> x mod 4=3 -> O mod 4=2 -> E mod 4=0 -> G mod 4=1 ->
 15*(z-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*(128*A*x+E-(G-4))+
 15*((128*A+1)*x+O-3-(128*A*x+E)+(G-4))+5*(2*f+12*p+55) ->
 z mod 4=3.
Proof.
 intros F X U V K H.
 assert (E1:f=4*(f/4)) by (pose proof (Z.div_mod f 4 ltac:(lia));lia).
 rewrite E1,Z.mul_add_distr_r,Z.mul_1_l in H.
 pose proof (Z.div_mod x 4 ltac:(lia)).
 pose proof (Z.div_mod O 4 ltac:(lia)).
 pose proof (Z.div_mod E 4 ltac:(lia)).
 pose proof (Z.div_mod G 4 ltac:(lia)).
 pose proof (Z.div_mod z 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound z 4 ltac:(lia)).
 lia.
Qed.
