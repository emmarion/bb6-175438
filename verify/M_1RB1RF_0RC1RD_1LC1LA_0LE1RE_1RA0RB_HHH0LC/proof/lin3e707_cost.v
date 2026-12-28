From L3 Require Import e107_to_e472_return e111_conv_to_int.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require lin3e93_sweep.
Import lin3e111_marg lin3e123_tg lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma half_square p :
 let x:=(p/2)%nat in
 p4 x*p4 x<=p4 p.
Proof.
 intro x. pose proof (Nat.div_mod p 2 ltac:(lia)). rewrite !p4_eq,<-Z.pow_add_r by lia.
 apply Z.pow_le_mono_r;unfold x;lia.
Qed.
(* One estimate for the cost polynomial, the rung margin, and the
   eighth power bound on the measured deficit. *)
Lemma square_cost p y : (128<=p)%nat -> 0<=y<=(8*Z.of_nat p+24)^2 ->
 274877906944*y^4<=p4 p.
Proof.
 intros H [N U]. pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). set (x:=(p/2)%nat).
 pose proof (pow4_grow x ltac:(unfold x;lia)) as A.
 change (2^43) with 8796093022208 in A.
 pose proof (half_square p) as D. fold x in D.
 assert (L:y<=400*(Z.of_nat x+2)^2) by (clear A D;nia).
 assert (B:y^4<=(400*(Z.of_nat x+2)^2)^4) by (apply Z.pow_le_mono_l;lia).
 assert (Sq:(8796093022208*(Z.of_nat x+2)^4)*(8796093022208*(Z.of_nat x+2)^4)<=
   2*p4 x*(2*p4 x)) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((400*(Z.of_nat x+2)^2)^4) with
   (25600000000*((Z.of_nat x+2)^4*(Z.of_nat x+2)^4)) in B by ring.
 replace (2*p4 x*(2*p4 x)) with (4*(p4 x*p4 x)) in Sq by ring.
 rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
Lemma poly_cost p P q : (128<=p)%nat -> (P<=2*p+1)%nat -> (q<=(4*P+16)^2)%nat ->
 1048576*(2048*(Z.of_nat q+2)^4)<=p4 p.
Proof.
 intros H U Q. rewrite Nat.pow_2_r in Q. apply Nat2Z.inj_le in Q. rewrite Nat2Z.inj_mul in Q.
 pose proof (square_cost p (Z.of_nat q+2) H ltac:(nia)). lia.
Qed.
Lemma fine_cost p q :
 (128<=p)%nat -> (q<=(4*p+16)^2)%nat -> 1048576*BQ q<=p4 p.
Proof. intros P Q. pose proof (poly_cost p p q P ltac:(lia) Q). pose proof (BQ_poly q). lia. Qed.
Theorem small_cost p q :
 (128<=p)%nat -> (q<=(4*p+16)^2)%nat -> BQ q<=p4 p.
Proof. intros P Q. pose proof (fine_cost p q P Q). pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). rewrite p4_eq in *. lia. Qed.
