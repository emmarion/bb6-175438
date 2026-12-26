From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e309_factors lin3e83_law lin3e35_kap lin3e27_geo lin3e223_place lin3e514_deficit lin3e549_second lin3e547_product lin3e92_inv lin3e302_pure lin3h78_sharp.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition unit2 ka :=
 let x2:=4^Z.of_nat (upperP ka) in let a:=4^Z.of_nat (PK ka) in let w:=base_power ka in
 (x2*x2*x2)*((a*a*a)*(w*w*w)).
Definition KLO2 ka := fLo lam2*((muL lam2*lam2^2)*(mLo*((17*Yq ka 20 5)*9600))).
Definition KHI2 ka := fHi lam2*((muL lam2*lam2^2)*(mHi*((17*Yq ka 20 5)*9601))).
Theorem base_bracket ka : (6<=ka)%nat -> 2^9<=base_power ka ->
 KLO2 ka*unit2 ka<=basePrice ka<=KHI2 ka*unit2 ka.
Proof.
 intros K W. assert (K3:(3<=ka)%nat) by lia.
 pose proof (bq_bracket ka W) as HBq. pose proof (magnify_bracket ka K3) as Mg. cbv zeta in HBq,Mg.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 assert (Y:0<=17*Yq ka 20 5) by (assert (0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;auto;lia);lia).
 pose proof (factor_bracket (upperP ka) lam2 ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)
   ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)) as F2.
 cbv zeta in F2.
 assert (C2:0<=muL lam2*lam2^2) by (vm_compute;discriminate).
 assert (L2:0<=fLo lam2) by (vm_compute;discriminate).
 assert (M0:0<=mLo) by (vm_compute;discriminate).
 unfold KLO2,KHI2,unit2. cbv zeta.
 replace (basePrice ka) with (factor (upperP ka) lam2*((muL lam2*lam2^2)*startMass ka))
   by (unfold basePrice;generalize (factor (upperP ka) lam2) (muL lam2) (lam2^2) (startMass ka);intros;ring).
 rewrite (start_form ka K).
 set (x2:=4^Z.of_nat (upperP ka)) in *.
 set (a:=4^Z.of_nat (PK ka)) in *. set (w:=base_power ka) in *.
 assert (X2:0<=x2*x2*x2) by (unfold x2;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xa:0<=a*a*a) by (unfold a;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xw:0<=w*w*w) by (unfold w,base_power;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (N96:0<=9600) by lia.
 pose proof (scale_bracket _ _ _ (17*Yq ka 20 5) _ _ _ _ _ M0 Xa Y N96 Xw Mg HBq) as S1.
 assert (P1:0<=mLo*(17*Yq ka 20 5*9600)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Q1:0<=a*a*a*(w*w*w)) by (apply Z.mul_nonneg_nonneg;assumption).
 exact (scale_bracket _ _ _ (muL lam2*lam2^2) _ _ _ _ _ L2 X2 C2 P1 Q1 F2 S1).
Qed.
Lemma chain3 x3 x2 a w : x3=65536*x2^4 -> x2=65536*a^4 -> a=16*w^4 ->
 x3=68719476736*((x2*x2*x2)*((a*a*a)*(w*w*w))*w).
Proof.
 intros E3 E2 Ea.
 assert (A2:x3=65536*(x2*x2*x2)*x2) by (rewrite E3;ring).
 assert (A3:x2=65536*(a*a*a)*a) by (rewrite E2;ring).
 assert (A4:a=16*(w*w*w)*w) by (rewrite Ea;ring).
 clear E3 E2 Ea. rewrite A2. clear A2. revert A3 A4.
 generalize (x2*x2*x2) (a*a*a) (w*w*w). intros c2 ca cw A3 A4.
 rewrite A3 at 1. rewrite A4 at 1. ring.
Qed.
Lemma top_unit2 ka : 4^Z.of_nat (upstairs ka)=68719476736*(unit2 ka*base_power ka).
Proof.
 unfold unit2. cbv zeta. apply chain3.
 - exact (pow_next (upperP ka)).
 - exact (pow_next (PK ka)).
 - exact (base_four ka).
Qed.
Lemma unit2_nonneg ka : 0<=unit2 ka.
Proof. unfold unit2,base_power. cbv zeta. repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
