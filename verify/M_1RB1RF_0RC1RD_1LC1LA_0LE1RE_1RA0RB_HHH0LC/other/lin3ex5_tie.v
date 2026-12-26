From Coq Require Import Arith Lia ZArith NArith Znumtheory.
From L3 Require Import lin3e27_geo lin3e83_law lin3e699_pin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pow2_div a b : 0<=b<=a -> (2^b | 2^a).
Proof. intro H. exists (2^(a-b)). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma small_multiple v e : 0<=v -> (2^v | e) -> Z.abs e<2^v -> e=0.
Proof.
 intros V [c ->] H. pose proof (Z.pow_pos_nonneg 2 v ltac:(lia) V) as P. rewrite Z.abs_mul,(Z.abs_eq (2^v)) in H by lia.
 destruct (Z.eq_dec c 0) as [->|N];[ring|]. nia.
Qed.
Lemma lam2_split n : 0<=n -> lam2^n=2^(16*n)*1021^(2*n).
Proof. intro N. rewrite !Z.pow_mul_r by lia. rewrite <-Z.pow_mul_l. reflexivity. Qed.
Lemma rel1021 : rel_prime 1021 2.
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
Theorem stop_gap k q a b : 16*(Z.of_nat q+2)<=pK k -> 0<Z.abs a<1021^(2*(Z.of_nat q+2)) ->
 2^(16*(Z.of_nat q+2))<=Z.abs (a*2^pK k-b*measured k q).
Proof.
 intros L A. set (n:=Z.of_nat q+2) in *. assert (N:0<=n) by (unfold n;lia).
 assert (M:measured k q=Yq k 20 5*(2^(16*n)*1021^(2*n))).
 { unfold measured. rewrite Nat2Z.inj_add. change (Z.of_nat 2) with 2. fold n. rewrite lam2_split by exact N. reflexivity. }
 destruct (Z.le_gt_cases (2^(16*n)) (Z.abs (a*2^pK k-b*measured k q))) as [H|H];[exact H|exfalso].
 apply small_multiple in H;[|lia|].
 2:{ rewrite M. apply Z.divide_sub_r;[apply Z.divide_mul_r,pow2_div;lia|]. exists (b*Yq k 20 5*1021^(2*n)). ring. }
 assert (D:(1021^(2*n) | 2^pK k*a)). { exists (b*Yq k 20 5*2^(16*n)). rewrite M in H. rewrite (Z.mul_comm _ a). transitivity (b*(Yq k 20 5*(2^(16*n)*1021^(2*n))));[lia|ring]. }
 apply Gauss in D.
 2:{ apply Zpow_facts.rel_prime_Zpower;[lia|lia|exact rel1021]. }
 apply Z.divide_abs_r,Z.divide_pos_le in D;lia.
Qed.
Theorem tie_gap A B v : 0<=v -> (2^v | A) -> ~(2^(v+1) | A) -> (2^(v+1) | B) -> 2^v<=Z.abs (A-B).
Proof.
 intros V D N E. destruct (Z.le_gt_cases (2^v) (Z.abs (A-B))) as [H|H];[exact H|exfalso].
 apply small_multiple in H;[|exact V|].
 - apply N. replace A with B by lia. exact E.
 - apply Z.divide_sub_r;[exact D|]. eapply Z.divide_trans;[|exact E]. apply pow2_div. lia.
Qed.
Lemma odd_power o n : 0<=n -> Z.odd o=true -> Z.odd (o^n)=true.
Proof. intros N O. destruct (Z.eq_dec n 0) as [->|Z0];[reflexivity|]. rewrite Z.odd_pow by lia. exact O. Qed.
Lemma exact_two v m : 0<=v -> Z.odd m=true -> (2^v | 2^v*m) /\ ~(2^(v+1) | 2^v*m).
Proof.
 intros V O. split;[exists m;ring|]. intros [c H]. rewrite Z.pow_add_r in H by lia. change (2^1) with 2 in H.
 pose proof (Z.pow_pos_nonneg 2 v ltac:(lia) V). assert (E:m=2*c) by nia. rewrite E,Z.odd_mul in O. discriminate O.
Qed.
Theorem row_exact s o mu w v j n : 0<=s -> 0<=w -> 0<=j -> 0<=n -> Z.odd o=true -> Z.odd mu=true -> Z.odd v=true ->
 let M:=mu^j*(2^s*o)^n*(2^w*v) in (2^(s*n+w) | M) /\ ~(2^(s*n+w+1) | M).
Proof.
 intros S W J N O U X M. replace M with (2^(s*n+w)*(mu^j*o^n*v)).
 - apply exact_two;[nia|]. rewrite !Z.odd_mul,(odd_power mu j J U),(odd_power o n N O),X. reflexivity.
 - unfold M. rewrite Z.pow_add_r by nia. rewrite (Z.pow_mul_r 2 s n) by lia. rewrite Z.pow_mul_l. ring.
Qed.
