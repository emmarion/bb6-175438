From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e20_zone lin3e305_poly lin3e305_room lin3e305_transfer lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor lamNext lamT kapT row_scale.
Local Open Scope Z_scope.
Local Opaque lam3 childWeight.
Local Open Scope Z_scope.
Local Transparent lamNext.
Lemma child_coefficient l : 2<=l -> l^7*muL l<=lamNext l^2.
Proof.
 intro L. assert (H:l<=muL l) by (unfold muL;lia).
 unfold lamNext.
 replace (l^7*muL l) with (l^4*muL l*l^3) by ring.
 replace (((l*muL l)^2)^2) with (l^4*muL l*muL l^3) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg|]|apply Z.pow_le_mono_l];lia.
Qed.
Local Transparent childWeight row_scale.
Lemma price_coefficient k i V :
 0<=V ->
 childWeight (PL k (S i)) (lamT i) V * row_scale k i <=
 2^14*lamNext (lamT i)^3*V * row_scale k (S i).
Proof.
 intro B. set (P:=PL k (S i)). set (l:=lamT i).
 change (factor P l*(muL l*(l^3*V))*(l*4^Z.of_nat P)<=
   2^14*lamNext l^3*V*(lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as H. fold l in H. pose proof (lamNext_ge l H).
 assert (M:0<=muL l) by (unfold muL;lia).
 rewrite quartic_size. set (x:=4^Z.of_nat P).
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_r.
   + repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia.
   + exact (factor_bound P l H).
 - fold x. transitivity ((2^30*x^4*lamNext l^2*V)*(l^7*muL l)).
   + apply Z.eq_le_incl. ring.
   + transitivity ((2^30*x^4*lamNext l^2*V)*lamNext l^2).
     * apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|].
       exact (child_coefficient l H).
     * apply Z.eq_le_incl. ring.
Qed.
Local Opaque childWeight row_scale.
Lemma price_transfer k i V F j :
 let l:=lamT i in let p:=PL k (S i) in
 0<=V -> 0<=F -> 0<=j ->
 2^(F+14+4*(j+3))*l^(4*j+12)*V<=row_scale k i ->
 2^F*lamT (S i)^j*childWeight p l V<=row_scale k (S i).
Proof.
 intros l p B G J W. pose proof (lamT_ge i) as L. fold l in L.
 pose proof (lamNext_ge l L) as N.
 change (2^F*lamNext l^j*childWeight p l V<=row_scale k (S i)).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos k i))).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|exact (price_coefficient k i V B)].
 - rewrite !Z.mul_assoc,(Z.mul_comm (row_scale k (S i))).
   apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k (S i));lia|].
   eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact B|].
   rewrite (Z.pow_add_r 2 (F+14)),(Z.pow_add_r 2 F) by lia.
   fold l. replace (2^F*lamNext l^j*2^14*lamNext l^3) with
     (2^F*2^14*(lamNext l^j*lamNext l^3)) by ring.
   rewrite <-(Z.pow_add_r (lamNext l) j 3) by lia. rewrite <-(Z.mul_assoc (2^F*2^14) (2^(4*(j+3)))).
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|].
   replace (4*j+12) with (4*(j+3)) by ring. rewrite <-Z.pow_mul_l,Z.pow_mul_r by lia.
   apply Z.pow_le_mono_l. split;[lia|].
   unfold lamNext. replace ((2*l)^4) with ((l*(4*l))^2) by ring.
   apply Z.pow_le_mono_l;unfold muL;nia.
Qed.
