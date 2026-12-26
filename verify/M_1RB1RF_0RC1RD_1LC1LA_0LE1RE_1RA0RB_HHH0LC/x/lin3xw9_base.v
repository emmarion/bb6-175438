(* lin3xw9_base (stage lin3xw9): THE FIRST LEVELS AND THE CLOSED CONDITIONS, THEN THE FOUR TOP TESTS FOR EVERY j.
   s_cond / t_cond: five fixed integer inequalities (a few thousand bits), by vm_compute.
   The first levels (row j = 0 at k = 5, 6, 7 for depths 0, 1, 2; row j = 1 at k = 9 for depth 3): lamT 1^64 <= 2^9470 and
   (lamT 2 - 1)^16 >= 2^9533 replace the large powers, the powers of 2 cancel, and what is left is compared by vm_compute.
   Then safeN / highN follow from the surrogates (muL l <= 4l, 4(l-1) <= muL l). *)
From L3 Require lin3xw9_num lin3w11_rows lin3w11_mass lin3w13_rootg lin3e83_law lin3e555_order lin3e40_w4 lin3e35_kap.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Local Opaque lamT.
Local Notation KU := lin3w11_mass.KU.
Local Notation KL := lin3w11_mass.KL.
Local Notation cR := lin3w11_mass.cR.
Local Notation pK := lin3e83_law.pK.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation SA := lin3xw9_num.SA.
Local Notation SB := lin3xw9_num.SB.
Local Notation TA := lin3xw9_num.TA.
Local Notation TB := lin3xw9_num.TB.

Lemma blk_up (x b:Z) (B q r:nat) : 0<=x -> 0<=b -> x^Z.of_nat B<=2^b -> x^Z.of_nat (B*q+r)<=2^(b*Z.of_nat q)*x^Z.of_nat r.
Proof.
 intros X0 b0 H. rewrite Nat2Z.inj_add,Z.pow_add_r,Nat2Z.inj_mul,Z.pow_mul_r,Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact H].
Qed.
Lemma blk_dn (x b:Z) (B q r:nat) : 0<=x -> 0<=b -> 2^b<=x^Z.of_nat B -> 2^(b*Z.of_nat q)*x^Z.of_nat r<=x^Z.of_nat (B*q+r).
Proof.
 intros X0 b0 H. rewrite Nat2Z.inj_add,Z.pow_add_r,Nat2Z.inj_mul,Z.pow_mul_r,Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact H].
Qed.
Lemma two_split (n m:Z) : 0<=m<=n -> 2^n=2^(n-m)*2^m.
Proof. intro M. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma four_two (i:Z) : 0<=i -> 4^i=2^(2*i).
Proof. intro I. rewrite Z.pow_mul_r by lia. reflexivity. Qed.

Theorem s_base_gen e h c (B q r:nat) (b:Z) : h=(B*q+r)%nat -> 0<=b -> 0<=c -> lamT 1^Z.of_nat B<=2^b ->
 2*Z.of_nat (h/2)+b*Z.of_nat q+c<=36+pK e ->
 4097*(lamT 1^Z.of_nat r*KU e 0)<=1024*(lamT 1-1)*2^(36+pK e-(2*Z.of_nat (h/2)+b*Z.of_nat q+c)) -> SA e h c 0<=SB e 0.
Proof.
 intros Eh b0 c0 HB M Fin. unfold lin3xw9_num.SA,lin3xw9_num.SB. change (0+e)%nat with e. unfold lin3w11_mass.cR. change (36+16*Z.of_nat 0) with 36.
 pose proof (lin3e40_w4.lamT_ge 1) as L1. pose proof (lin3xw9_num.ku_pos e 0) as K0. assert (P0:0<=pK e) by (unfold lin3e83_law.pK;apply Zle_0_nat).
 set (m:=2*Z.of_nat (h/2)+b*Z.of_nat q+c) in *. set (x:=lamT 1) in *. set (K:=KU e 0) in *.
 apply Z.le_trans with (4097*(x^Z.of_nat r*K)*2^m).
 - apply Z.le_trans with (4097*(4^Z.of_nat (h/2)*(2^(b*Z.of_nat q)*x^Z.of_nat r)*K*2^c)).
   + rewrite Eh. apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg_r;[lia|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. rewrite <-Eh. subst h. apply blk_up;[lia|lia|exact HB].
   + apply Z.eq_le_incl. unfold m. rewrite four_two by lia. rewrite !Z.pow_add_r by nia. ring.
 - replace (1024*((x-1)*2^36*2^pK e)) with (1024*(x-1)*2^(36+pK e)) by (rewrite Z.pow_add_r by lia;ring).
   rewrite (two_split (36+pK e) m) by lia. replace (1024*(x-1)*(2^(36+pK e-m)*2^m)) with (1024*(x-1)*2^(36+pK e-m)*2^m) by ring. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. exact Fin.
Qed.
Theorem t_base_gen (h B q r:nat) (b:Z) : h=(B*q+r)%nat -> 0<=b -> 2^b<=(lamT 2-1)^Z.of_nat B ->
 2*Z.of_nat (h/2)+b*Z.of_nat q<=54+pK 9 -> 16*lamT 2*2^(54+pK 9-(2*Z.of_nat (h/2)+b*Z.of_nat q))<=(lamT 2-1)^Z.of_nat r*KL 9 1 -> TA 1<=TB h 1.
Proof.
 intros Eh b0 HB M Fin. unfold lin3xw9_num.TA,lin3xw9_num.TB. change (1+8)%nat with 9%nat. unfold lin3w11_mass.cR. change (36+16*Z.of_nat 1) with 52. change (2*Z.of_nat 1) with 2.
 pose proof (lin3e40_w4.lamT_ge 2) as L2. pose proof (lin3xw9_num.kl_pos' 9 1) as K0. pose proof (Zle_0_nat (lin3e35_kap.P0K 9)) as P0. change (Z.of_nat (lin3e35_kap.P0K 9)) with (pK 9) in P0.
 revert M Fin P0. generalize (pK 9) as p9. intros p9 M Fin P0.
 set (m:=2*Z.of_nat (h/2)+b*Z.of_nat q) in *. set (x:=lamT 2) in *. set (K:=KL 9 1) in *.
 apply Z.le_trans with (16*x*2^(54+p9-m)*2^m).
 - replace (16*x*2^(54+p9-m)*2^m) with (16*x*(2^(54+p9-m)*2^m)) by ring. rewrite <-two_split by lia. replace (16*(x*2^52*2^p9)*2^2) with (16*x*(2^52*2^p9*2^2)) by ring. rewrite <-!Z.pow_add_r by lia.
   apply Z.eq_le_incl. f_equal. f_equal. lia.
 - apply Z.le_trans with ((x-1)^Z.of_nat r*K*2^m);[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact Fin]|].
   apply Z.le_trans with (4^Z.of_nat (h/2)*(2^(b*Z.of_nat q)*(x-1)^Z.of_nat r)*K).
   + apply Z.eq_le_incl. unfold m. rewrite (four_two (Z.of_nat (h/2))) by lia. rewrite Z.pow_add_r by nia. ring.
   + apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. rewrite Eh. apply blk_dn;[lia|lia|exact HB].
Qed.

(* ---- the closed facts *)
Lemma cond0 : lin3xw9_num.s_cond 5 48 22. Proof. unfold lin3xw9_num.s_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma cond1 : lin3xw9_num.s_cond 6 206 73. Proof. unfold lin3xw9_num.s_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma cond2 : lin3xw9_num.s_cond 7 837 283. Proof. unfold lin3xw9_num.s_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma cond3 : lin3xw9_num.t_cond 3364. Proof. unfold lin3xw9_num.t_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma lam1_blk : lamT 1^64<=2^9470. Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma lam2_blk : 2^9533<=(lamT 2-1)^16. Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma base0 : SA 5 48 22 0<=SB 5 0.
Proof. apply (s_base_gen 5 48 22 64 0 48 9470);[reflexivity|lia|lia|exact lam1_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma base1 : SA 6 206 73 0<=SB 6 0.
Proof. apply (s_base_gen 6 206 73 64 3 14 9470);[reflexivity|lia|lia|exact lam1_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma base2 : SA 7 837 283 0<=SB 7 0.
Proof. apply (s_base_gen 7 837 283 64 13 5 9470);[reflexivity|lia|lia|exact lam1_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma base3 : TA 1<=TB 3364 1.
Proof. apply (t_base_gen 3364 16 210 4 9533);[reflexivity|lia|exact lam2_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.

(* ---- from the surrogates to the tests *)
Lemma gain_le (l:Z) (h i:nat) : 2<=l -> (i<=h)%nat -> gainAt l h i<=4^Z.of_nat i*l^Z.of_nat h.
Proof.
 intros L I. unfold lin3e555_order.gainAt,muL. replace (Z.of_nat h) with (Z.of_nat i+Z.of_nat (h-i)) by lia. rewrite Z.pow_add_r by lia.
 rewrite Z.mul_assoc,<-Z.pow_mul_l. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. lia.
Qed.
Lemma gain_ge (l:Z) (h i:nat) : 2<=l -> (i<=h)%nat -> 4^Z.of_nat i*(l-1)^Z.of_nat h<=gainAt l h i.
Proof.
 intros L I. unfold lin3e555_order.gainAt,muL. replace (Z.of_nat h) with (Z.of_nat i+Z.of_nat (h-i)) by lia. rewrite Z.pow_add_r by lia.
 rewrite Z.mul_assoc,<-Z.pow_mul_l. apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia|apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia].
Qed.
Theorem safe_of e h c j : 0<=c -> SA e h c j<=SB e j -> lin3w11_rows.safeN (j+e) j h.
Proof.
 intros C0 H. unfold lin3w11_rows.safeN,lin3w11_rows.topN. rewrite lin3w13_rootg.bp_form. unfold lin3xw9_num.SA,lin3xw9_num.SB in H.
 pose proof (lin3e40_w4.lamT_ge (S j)) as L. pose proof (lin3xw9_num.ku_pos (j+e) j) as K0. assert (Z1:1<=2^c) by (apply (Z.pow_le_mono_r 2 0);lia).
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_l;[lia|].
 apply Z.le_trans with (4^Z.of_nat (h/2)*lamT (S j)^Z.of_nat h*KU (j+e) j).
 - apply Z.mul_le_mono_nonneg_r;[lia|]. apply gain_le;[lia|]. apply Nat.div_le_upper_bound;lia.
 - assert (0<=4^Z.of_nat (h/2)*lamT (S j)^Z.of_nat h*KU (j+e) j) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg|];lia). nia.
Qed.
Theorem high_of h j : TA j<=TB h j -> lin3w11_rows.highN (j+8) j h (h/2).
Proof.
 intro H. unfold lin3w11_rows.highN. rewrite lin3w13_rootg.bp_form. unfold lin3xw9_num.TA,lin3xw9_num.TB in H.
 pose proof (lin3e40_w4.lamT_ge (S j)) as L. pose proof (lin3xw9_num.kl_pos' (j+8) j) as K0. assert (Z1:1<=2^(2*Z.of_nat j)) by (apply (Z.pow_le_mono_r 2 0);lia).
 assert (W:0<=16*(lamT (S j)*cR j*2^pK (j+8))) by (unfold lin3w11_mass.cR;repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;unfold lin3e83_law.pK;lia).
 apply Z.le_trans with (16*(lamT (S j)*cR j*2^pK (j+8))*2^(2*Z.of_nat j));[nia|]. refine (Z.le_trans _ _ _ H _).
 apply Z.mul_le_mono_nonneg_r;[lia|]. apply gain_ge;[lia|]. apply Nat.div_le_upper_bound;lia.
Qed.

(* ---- the four top tests, every j *)
Theorem safe_top0 j : lin3w11_rows.safeN (j+5) j 48.
Proof. apply (safe_of 5 48 22);[lia|]. apply lin3xw9_num.s_all;[lia|lia|exact cond0|exact base0]. Qed.
Theorem safe_top1 j : lin3w11_rows.safeN (j+6) j 206.
Proof. apply (safe_of 6 206 73);[lia|]. apply lin3xw9_num.s_all;[lia|lia|exact cond1|exact base1]. Qed.
Theorem safe_top2 j : lin3w11_rows.safeN (j+7) j 837.
Proof. apply (safe_of 7 837 283);[lia|]. apply lin3xw9_num.s_all;[lia|lia|exact cond2|exact base2]. Qed.
Theorem high_top3 j : lin3w11_rows.highN (j+9) (S j) 3364 1682.
Proof. replace (j+9)%nat with (S j+8)%nat by lia. exact (high_of 3364 (S j) (lin3xw9_num.t_all 3364 cond3 base3 (S j) ltac:(lia))). Qed.
