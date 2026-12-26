From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e42_fast lin3e20_zone lin3e305_poly lin3e305_room lin3e311_factor.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor lamT kapT row_scale.
From L3 Require Import lin3e644_floor.
Local Open Scope Z_scope.
Lemma charge_prepaid l x p k :
 2<=l -> 0<=p -> 24*p+32<=x -> k<=l*x ->
 4*(spread l*((l-1)*(18*p+166+64*x)+10*k)) <= 2^20*x^3*l^3*lamNext l^2.
Proof.
 intros L P X K. pose proof (spread_size l L) as [U V].
 assert (D:(l-1)*(18*p+166+64*x)+10*k<=90*l*x) by nia.
 eapply Z.le_trans with (4*(32*l^3*(90*l*x))).
 - apply Z.mul_le_mono_nonneg_l;[lia|].
   eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V].
 - replace (4*(32*l^3*(90*l*x))) with (11520*x*l^3*l) by ring.
   assert (M:l<=lamNext l).
   { unfold lamNext. assert (T:l<=l*muL l) by (unfold muL;nia).
     eapply Z.le_trans;[exact T|]. replace (l*muL l) with ((l*muL l)^1) at 1 by ring.
     apply Z.pow_le_mono_r;lia. }
   assert (T:x<=x^3) by (replace x with (x^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   assert (G:l<=lamNext l^2) by nia.
   apply Z.mul_le_mono_nonneg;[nia| |lia|exact G].
   apply Z.mul_le_mono_nonneg_r;[nia|lia].
Qed.
Local Transparent row_scale.
Lemma prepaid_floor k i :
 (7<=k)%nat ->
 let P:=PL k (S i) in
 4*vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=factor P (lamT i).
Proof.
 intros K P. pose proof (kappa_limit k i ltac:(lia)) as A. pose proof (lamT_ge i) as L.
 pose proof (regA_PL k (S i) ltac:(lia)) as R. fold P in R.
 pose proof (wide_size P (proj1 R)) as H.
 pose proof (cost_all P R) as C.
 unfold row_scale in A. fold P in A.
 unfold vL. rewrite (Z.add_comm (_*_)),kapT_S,lamT_S,kapLv_form. fold P.
 fold (spread (lamT i)).
 replace (9*Z.of_nat (Pnx P)+111-4-CONL P) with
    (18*Z.of_nat P+166+64*4^Z.of_nat P) by (unfold Pnx;lia).
 eapply Z.le_trans;[exact (charge_prepaid (lamT i) (4^Z.of_nat P) (Z.of_nat P) (kapT k i) L ltac:(lia) ltac:(lia) A)|].
 exact (factor_floor P _ L).
Qed.
Local Transparent lamNext.
Lemma from_weight l V X F :
 2<=l -> 0<F -> 0<X -> lamNext l*X=F*(muL l*(l^3*V)) ->
 F<=4*X.
Proof.
 intros L B C E. unfold lamNext in E.
 assert (M:0<muL l<=4*l) by (unfold muL;lia).
 assert (A:0<l^2*muL l) by nia.
 assert (H:muL l*X=F*l*V).
 { apply (Z.mul_reg_l _ _ (l^2*muL l));[lia|].
   replace (l^2*muL l*(muL l*X)) with ((l*muL l)^2*X) by ring.
   rewrite E. ring. }
 assert (T:1<=V) by nia.
 assert (W:F*l<=F*l*V) by (replace (F*l) with (F*l*1) at 1 by ring;apply Z.mul_le_mono_nonneg_l;nia).
 assert (D:muL l*X<=4*l*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 nia.
Qed.
