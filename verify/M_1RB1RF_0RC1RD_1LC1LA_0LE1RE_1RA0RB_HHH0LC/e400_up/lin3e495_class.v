From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e92_inv lin3e9_inv lin3e27_geo lin3e224_class lin3e495_odd lin3e38_k2.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shift_exp i t := 4*Z.of_nat i-6-8*Z.of_nat t.
Definition upper_displacement ka i t :=
 vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t))).
Lemma upper_factor ka i t :
 (3<=ka)%nat -> 0<=shift_exp i t ->
 exists u,Z.Odd u /\ upper_displacement ka i t=u*2^shift_exp i t.
Proof.
 intros K T. unfold upper_displacement. rewrite factor_balance,(vv_tok ka K)
    by (unfold expOK;unfold shift_exp in T;lia).
 unfold Yq. rewrite p2_pow. replace (2+t-2)%nat with t by lia.
 exists (magnify ka*(17*1479*cqK ka*1021^Z.of_nat t*(5*Bq ka-1))).
 split;[|unfold shift_exp;ring].
 apply odd_product;[apply odd_magnitude|]. apply odd_product;[|apply odd_Bq].
 apply odd_product;[|apply odd_power;exists 510;reflexivity].
 apply odd_product;[exists 12571;reflexivity|]. unfold cqK.
 exists (43+15*uK ka). ring.
Qed.
Theorem upper_precision ka i t b :
 (3<=ka)%nat -> 0<=shift_exp i t -> 0<=b ->
 ((2^b | upper_displacement ka i t) <-> b<=shift_exp i t).
Proof.
 intros K T H. destruct (upper_factor ka i t K T) as (u & U & E).
 rewrite E. split;[apply odd_cut;assumption|].
 intro B. exists (u*2^(shift_exp i t-b)). rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia.
 replace (shift_exp i t-b+b) with (shift_exp i t) by lia. reflexivity.
Qed.
Theorem upper_class_exact ka i t : (3<=ka)%nat -> 0<=shift_exp i t ->
 (balanced ka (remT ka i (2+t)) mod mZ (ka+5)=c2K ka <-> largeExp ka i t).
Proof.
 intros K T. split;[|apply upper_class;exact K].
 intro H. pose proof (hres2_K ka K) as V.
 set (M:=mZ (ka+5)) in *. assert (P:0<M) by apply mZ_pos.
 assert (D:(M | upper_displacement ka i t)).
 { apply Z.mod_divide;[lia|]. unfold upper_displacement,vL.
   rewrite Z.add_comm. rewrite Zplus_mod in V |- *.
   rewrite <- (Zmult_mod_idemp_r _ (lam2-1) M),H. exact V. }
 unfold M,mZ in D. change ((2^2)^Z.of_nat (S (ka+5)) | upper_displacement ka i t) in D.
 rewrite <-Z.pow_mul_r in D by lia.
 apply (proj1 (upper_precision ka i t (2*Z.of_nat (S (ka+5))) K T ltac:(lia))) in D.
 unfold shift_exp in D. unfold largeExp. lia.
Qed.
