From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_law lin3e20_zone lin3e27_merge lin3e38_sz lin3e102_model.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e104_cst lin3e38_lvk.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tight_ceiling n (HS:SzOK n) r : (5<=n)%nat -> 4*r <= 4^Z.of_nat n ->
 4*(128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0)
   < 5 * 4 ^ Z.of_nat (PEof n).
Proof.
 intros NN H0. pose proof (p4_lin n NN) as Lin. pose proof (proj1 HS) as HR. pose proof (proj1 HR) as Hn.
 replace (PEof n) with (2*S n+2)%nat by (unfold PEof;lia).
 rewrite <- (mPE_R n HS), <- (mpsiE0_R n HS). unfold mPE,mpsiE0.
 rewrite (mcK_R n HS). set (p:=Z.of_nat n) in *.
 pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL.
 pose proof (n_A n HR) as EN. pose proof (A_big n HR) as EB.
 assert (E1: 4 ^ Z.of_nat (2*S n+2) = 256 * (4 ^ p * 4 ^ p)).
 { replace (Z.of_nat (2*S n+2)) with (p+p+4) by (unfold p;lia).
   rewrite !Z.pow_add_r by (unfold p;lia). change (4^4) with 256. ring. }
  assert (E2 : 4 * 4 ^ (2 * p - 1) = 4 ^ p * 4 ^ p).
  { replace (4 ^ p * 4 ^ p) with (4 ^ (2 * p - 1 + 1)) by (rewrite <- Z.pow_add_r by (unfold p;lia); f_equal; unfold p;lia).
    rewrite Z.pow_add_r by (unfold p;lia). change (4 ^ 1) with 4. ring. }
  assert (E3 : 16 ^ Z.of_nat (S n) = 16 * (4 ^ p * 4 ^ p)).
  { change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by (unfold p;lia). replace (2 * Z.of_nat (S n)) with (p + p + 2) by (unfold p;lia).
    rewrite !Z.pow_add_r by (unfold p;lia). change (4 ^ 2) with 16. ring. }
  assert (E4 : 4 ^ Z.of_nat (S n) = 4 * 4 ^ p) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by (unfold p;lia); reflexivity).
  rewrite E1. rewrite E3, E4 in EcK.
  assert (EKC : mK p + mCw p = 12 * Z.of_N (LpN n) - 12 * p - 20) by (unfold mK, mCw,p; rewrite mL_L; ring).
  rewrite EKC.
 fold p in EL,EN,EB,EcK.
 fold p in Lin.
 assert (M:4^p*(79*4^p) <= 4^p*(5*(12*Z.of_N (LpN n)-12*p-20))).
 { apply Z.mul_le_mono_nonneg_l;unfold p in *;lia. }
 assert (T:1000000 * 4^p <= 4^p * 4^p) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (R:4^p*(4*r)<=4^p*4^p) by (apply Z.mul_le_mono_nonneg_l;unfold p in *;lia).
 replace (4^p*(5*(12*Z.of_N (LpN n)-12*p-20))) with (5*(4^p*(12*Z.of_N (LpN n)-12*p-20))) in M by ring.
 replace (4^p*(79*4^p)) with (79*(4^p*4^p)) in M by ring.
 replace (4^p*(4*r)) with (4*(4^p*r)) in R by ring.
 replace (128*4^p*r) with (128*(4^p*r)) by ring.
 unfold p in *. lia.
Qed.
