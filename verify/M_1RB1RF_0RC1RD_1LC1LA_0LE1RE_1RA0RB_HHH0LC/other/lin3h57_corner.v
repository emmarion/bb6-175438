From L3 Require lin3e252_poly lin3e27_geo lin3e39_inst lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h41_four.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e27_geo lin3h22_values lin3e252_poly lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3h41_four.
Local Open Scope Z_scope.
Definition P2 (a b:nat) (x:Z) : Prop := 0<=x<=2^Z.of_nat a*lam3^Z.of_nat b.
Lemma lam3_pow2 : 2^147<=lam3.
Proof. rewrite lin3e252_poly.lam3_num. apply Z.leb_le. reflexivity. Qed.
Lemma lam3_one : 1<=lam3.
Proof. pose proof lam3_sixteen. lia. Qed.
Lemma p2_le a b x y : P2 a b y -> 0<=x<=y -> P2 a b x.
Proof. unfold P2. intros [_ H] [A B]. split;[exact A|exact (Z.le_trans _ _ _ B H)]. Qed.
Lemma p2_mul a b a' b' x y : P2 a b x -> P2 a' b' y -> P2 (a+a') (b+b') (x*y).
Proof.
 unfold P2. intros [X0 X1] [Y0 Y1]. rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 split;[apply Z.mul_nonneg_nonneg;assumption|].
 revert X0 X1 Y0 Y1.
 generalize (2^Z.of_nat a),(lam3^Z.of_nat b),(2^Z.of_nat a'),(lam3^Z.of_nat b'). intros p q r s X0 X1 Y0 Y1.
 replace (p*r*(q*s)) with ((p*q)*(r*s)) by ring. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma p2_one : P2 0 0 1.
Proof. unfold P2. change (Z.of_nat 0) with 0. rewrite !Z.pow_0_r. lia. Qed.
Lemma p2_pow n a b x : P2 a b x -> P2 (n*a) (n*b) (x^Z.of_nat n).
Proof.
 intro H. induction n as [|n IH].
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. exact p2_one.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. exact (p2_mul _ _ _ _ _ _ H IH).
Qed.
Lemma p2_const c a : 0<=c<=2^Z.of_nat a -> P2 a 0 c.
Proof. unfold P2. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_r. intro H. exact H. Qed.
Lemma p2_four k : P2 (2*k) 0 (4^Z.of_nat k).
Proof.
 apply p2_const. split;[apply Z.pow_nonneg;lia|].
 rewrite Nat2Z.inj_mul. change (Z.of_nat 2) with 2. rewrite Z.pow_mul_r by lia. change (2^2) with 4. apply Z.le_refl.
Qed.
Lemma p2_lam3 : P2 0 1 lam3.
Proof. unfold P2. change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1. rewrite Z.pow_0_r,Z.pow_1_r. pose proof lam3_one. lia. Qed.
Lemma next_sharp l : 1<=l -> 1<=lamNext l<=16*l^4.
Proof.
 intro L. unfold lamNext,muL.
 assert (A:1<=l*(4*l-3)) by nia.
 assert (B:l*(4*l-3)<=4*l^2) by nia.
 split;[nia|].
 replace (16*l^4) with ((4*l^2)^2) by ring.
 apply Z.pow_le_mono_l. lia.
Qed.
Lemma p2_next a b l : 1<=l -> P2 a b l -> P2 (4+4*a) (0+4*b) (lamNext l).
Proof.
 intros L H. destruct (next_sharp l L) as (N1 & N2).
 apply (p2_le _ _ _ (16*l^Z.of_nat 4));[|change (Z.of_nat 4) with 4;lia].
 apply p2_mul;[apply p2_const;change (Z.of_nat 4) with 4;lia|exact (p2_pow 4 a b l H)].
Qed.
Lemma p2_lam4 : P2 4 4 (lamT 2).
Proof. exact (p2_next 0 1 lam3 lam3_one p2_lam3). Qed.
Lemma p2_lam5 : P2 20 16 (lamT 3).
Proof. pose proof (lam_low 2) as L. exact (p2_next 4 4 (lamT 2) ltac:(lia) p2_lam4). Qed.
Lemma cf_sharp l u k : 1<=l -> (k<=u)%nat -> 0<=cfL l u k<=4^Z.of_nat k*l^Z.of_nat u.
Proof.
 intros L H. unfold cfL,muL.
 assert (P1:0<=(4*l-3)^Z.of_nat k) by (apply Z.pow_nonneg;lia).
 assert (P2':0<=l^Z.of_nat (u-k)) by (apply Z.pow_nonneg;lia).
 split;[apply Z.mul_nonneg_nonneg;assumption|].
 replace (Z.of_nat u) with (Z.of_nat k+Z.of_nat (u-k)) by lia.
 rewrite Z.pow_add_r by lia.
 replace (4^Z.of_nat k*(l^Z.of_nat k*l^Z.of_nat (u-k))) with ((4*l)^Z.of_nat k*l^Z.of_nat (u-k)) by (rewrite Z.pow_mul_l;ring).
 apply Z.mul_le_mono_nonneg_r;[exact P2'|]. apply Z.pow_le_mono_l. lia.
Qed.
Lemma p2_cf a b l u k : 1<=l -> P2 a b l -> (k<=u)%nat -> P2 (2*k+u*a) (0+u*b) (cfL l u k).
Proof.
 intros L H K. apply (p2_le _ _ _ _ (p2_mul _ _ _ _ _ _ (p2_four k) (p2_pow u a b l H))). exact (cf_sharp l u k L K).
Qed.
Lemma coef_sharp u k : (k<=u)%nat -> 0<=coefAt u k<=2^Z.of_nat (2*k)*wt u.
Proof.
 intro H. unfold coefAt. pose proof lam3_one as L. pose proof (wt_pos (u-k)) as W.
 replace (wt u) with (wt ((u-k)+k)) by (f_equal;lia). rewrite wt_add.
 destruct (p2_four k) as (_ & F). change (Z.of_nat 0) with 0 in F. rewrite Z.pow_0_r,Z.mul_1_r in F.
 assert (M:0<=muL lam3^Z.of_nat k<=4^Z.of_nat k*lam3^Z.of_nat k).
 { unfold muL. split;[apply Z.pow_nonneg;lia|]. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. lia. }
 assert (L0:0<=lam3^Z.of_nat k) by (apply Z.pow_nonneg;lia).
 revert M F L0 W. generalize (muL lam3^Z.of_nat k),(4^Z.of_nat k),(lam3^Z.of_nat k),(2^Z.of_nat (2*k)),(wt (u-k)).
 clear. intros mu f l t w M F L0 W. split;[nia|].
 apply (Z.le_trans _ (f*l*w));[apply Z.mul_le_mono_nonneg_r;lia|].
 replace (t*(l*w)) with (t*l*w) by ring. apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Lemma under_wt (a b c m u:nat) X Y : P2 a b X -> 0<=Y<=2^Z.of_nat c*wt u -> (a+c<=147*m)%nat -> X*Y<=wt (u+b+m).
Proof.
 unfold P2. intros [X0 X1] [Y0 Y1] H.
 rewrite (wt_add (u+b) m),(wt_add u b).
 pose proof (wt_pos u) as W. pose proof lam3_one as L. pose proof lam3_pow2 as L2.
 assert (T:2^Z.of_nat a*2^Z.of_nat c<=lam3^Z.of_nat m).
 { rewrite <-Z.pow_add_r by lia. apply (Z.le_trans _ (2^(147*Z.of_nat m))).
   - apply Z.pow_le_mono_r;lia.
   - rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact L2]. }
 assert (A0:0<=2^Z.of_nat a) by (apply Z.pow_nonneg;lia).
 assert (C0:0<=2^Z.of_nat c) by (apply Z.pow_nonneg;lia).
 assert (B0:0<=lam3^Z.of_nat b) by (apply Z.pow_nonneg;lia).
 revert X0 X1 Y0 Y1 T A0 C0 B0 W.
 generalize (2^Z.of_nat a),(2^Z.of_nat c),(lam3^Z.of_nat b),(lam3^Z.of_nat m),(wt u). clear.
 intros p r q s w X0 X1 Y0 Y1 T A0 C0 B0 W.
 apply (Z.le_trans _ ((p*q)*(r*w)));[apply Z.mul_le_mono_nonneg;assumption|].
 replace (p*q*(r*w)) with ((p*r)*(q*w)) by ring. apply Z.mul_le_mono_nonneg_r;[nia|exact T].
Qed.
