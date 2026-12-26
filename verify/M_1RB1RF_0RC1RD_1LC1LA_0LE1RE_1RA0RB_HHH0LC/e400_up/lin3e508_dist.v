From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_hcr lin3e503_price lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition distance (y:N) w := p4 w-Z.of_N y mod p4 w.
Lemma quad_pos w : 0<p4 w.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma quad_step w : p4 (S w)=4*p4 w.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma quad_plus a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma quad_le a b : (a<=b)%nat -> p4 a<=p4 b.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma dist_step y w : distance y (S w)=distance y w+(3-Z.of_N (part y w))*p4 w.
Proof.
 unfold distance,part. rewrite N2Z.inj_mod,N2Z.inj_div,N2Z.inj_pow,nat_N_Z.
 change (Z.of_N 4) with 4. rewrite <-p4_eq,quad_step,(Z.mul_comm 4).
 rewrite Z.rem_mul_r by (pose proof (quad_pos w);lia). ring.
Qed.
Lemma dist_le y a b : (a<=b)%nat -> distance y a<=distance y b.
Proof.
 intro H. induction H as [|b H IH];[lia|].
 rewrite dist_step. assert (L:(part y b<4)%N) by (unfold part;apply N.mod_lt;lia).
 pose proof (quad_pos b). nia.
Qed.
Lemma credit_dist y b s i :
 distance y (S (b+i))-distance y (S b)-4*Z.of_nat i <= 3*(funds y b s i-s).
Proof.
 induction i as [|i IH];[rewrite Nat.add_0_r;cbn [funds];lia|].
 cbn [funds]. rewrite Nat.add_succ_r,dist_step.
 pose proof (pow4_L (b+i)) as V. rewrite <-p4_eq in V.
 set (d:=part y (S (b+i))) in *.
 assert (L:(d<4)%N) by (unfold d,part;apply N.mod_lt;lia).
 unfold delta. destruct (N.leb_spec 2 d);nia.
Qed.
Lemma dist_lower y i e :
 (e<=2+i)%nat -> 7+4*Z.of_nat i<=distance y e -> 0<=funds y 1 3 i.
Proof.
 intros E X. pose proof (dist_le y e (S (1+i)) E).
 pose proof (credit_dist y 1 3 i).
 assert (B:distance y 2<=16) by (unfold distance;change (p4 2) with 16;pose proof (Z.mod_pos_bound (Z.of_N y) 16 ltac:(lia));lia).
 lia.
Qed.
