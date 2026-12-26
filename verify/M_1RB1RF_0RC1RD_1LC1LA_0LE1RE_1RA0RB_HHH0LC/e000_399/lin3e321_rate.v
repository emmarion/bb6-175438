From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e309_factors lin3e38_l1c lin3e83_law lin3e224_balance lin3e224_class lin3e308_narrow lin3e321_poly lin3e35_kap.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gainC l :=
 let m:=muL l in let L:=lamNext l in
 spread l*((L-1)*2048*128*(l*m^3-m^2)).
Lemma expand_gain l x :
 let m:=muL l in let L:=lamNext l in
 multiplier l (128*x) (1024*x^2)=
 gainC l*x^3+(-(spread l*((L-1)*2048*(1+4*l)*m^2)))*x^2+
 (spread l*(128*m^2*(1-L)))*x+
 spread l*(l*m^3+(1+4*l)*m^2+L*4*m).
Proof. unfold gainC,multiplier,slope. cbv zeta. ring. Qed.
Lemma gain_near P : 1024<=4^Z.of_nat P ->
 close (factor P lam2) (gainC lam2*(4^Z.of_nat P)^3).
Proof.
 intro H. unfold factor.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 - rewrite expand_gain. apply cubic;[exact H|vm_compute;discriminate|vm_compute;discriminate].
 - rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
   rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma token_form ka :
 17*(5*Bq ka-1)=tok (base_power ka).
Proof.
 unfold Bq,tok,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)),(Z.mul_comm 2 (pK ka)),!Z.pow_mul_r by lia.
 ring.
Qed.
Lemma mag_form ka : (3<=ka)%nat -> magnify ka=mag (4^Z.of_nat (PK ka)).
Proof.
 intro K. unfold magnify,upperSlope. rewrite (FF_A ka K). reflexivity.
Qed.
Lemma meter192 : close (1000*2^414*meter 5 8 192) (1631*base_power 5).
Proof.
 unfold close. split;[|split];apply Z.leb_le;vm_compute;reflexivity.
Qed.
