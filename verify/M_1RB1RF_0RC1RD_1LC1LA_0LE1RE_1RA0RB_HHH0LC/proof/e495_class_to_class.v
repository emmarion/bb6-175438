(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e184_to_e227_upper e30_to_e40_chk e33_to_e115_p10 e83_to_e89_tokj e89_to_e701_range.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e495_odd.
Import lin3e83_law lin3e224_balance lin3e224_class lin3e35_kap lin3e37_lean lin3e38_cyc.
Lemma odd_product x y : Z.Odd x -> Z.Odd y -> Z.Odd (x*y).
Proof.
 intros [a A] [b B]. exists (2*a*b+a+b). rewrite A,B. ring.
Qed.
Lemma odd_power x n : Z.Odd x -> Z.Odd (x^Z.of_nat n).
Proof.
 intro H. induction n as [|n IH].
 - exists 0. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply odd_product;assumption.
Qed.
Lemma even_power e : 1<=e -> Z.Even (p2 e).
Proof.
 intro H. exists (2^(e-1)). rewrite p2_pow.
 replace e with (Z.succ (e-1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma odd_Bq ka : Z.Odd (5*Bq ka-1).
Proof.
 unfold Bq. cbv zeta. assert (P:0<=pK ka) by (unfold pK;lia).
 destruct (even_power (3*pK ka+7) ltac:(lia)) as [a A].
 destruct (even_power (2*pK ka+5) ltac:(lia)) as [b B].
 destruct (even_power (pK ka+2) ltac:(lia)) as [c C].
 exists (5*(15*a+3*b-c)-1). lia.
Qed.
Lemma odd_magnitude ka : Z.Odd (magnify ka).
Proof.
 assert (E:Z.Even (upperSlope ka)).
 { unfold upperSlope.
   exists (FFK ka*(266863875*AvK ka-1046525) - 1021*64*4^Z.of_nat (PK ka)+2). ring. }
 destruct E as [s E]. unfold magnify. apply odd_product;[exists 133955712;reflexivity|].
 exists (133955712+255*267911425*s). lia.
Qed.
Lemma odd_cut a b c : 0<=a -> Z.Odd c -> (2^b | c*2^a) -> b<=a.
Proof.
 intros A [k K] [u U]. destruct (Z_le_dec b a);[assumption|].
 replace b with ((b-a-1)+1+a) in U by lia.
 rewrite !Z.pow_add_r in U by lia.
 assert (E:c=2*(u*2^(b-a-1))).
 { apply (Z.mul_reg_r _ _ (2^a));[apply Z.pow_nonzero;lia|].
   rewrite U. change (2^1) with 2. ring. }
 lia.
Qed.
End lin3e495_odd.

Module lin3e495_class.
Import lin3e83_law lin3e92_inv lin3e9_inv lin3e27_geo lin3e224_class lin3e495_odd lin3e38_k2.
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
End lin3e495_class.
