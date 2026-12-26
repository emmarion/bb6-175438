From L3 Require lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e214_ceiling lin3e104_cst lin3e27_merge lin3e35_size lin3e9_unit lin3e9_inv lin3e35_hcr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma threshold6 ka (K:(3<=ka)%nat) :
 let P:=PK ka in
 psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
 Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) +
 6 * 4 ^ Z.of_nat P - (12 * Z.of_nat P + 16) < KR P.
Proof.
 intro P. rewrite psiO_L1_gen. unfold P.
 rewrite (psiO_K ka K), uE_zero, (cQ_K ka K), (kap1_K ka K), (KR_K ka K). fold P.
 pose proof (pow4_L P) as EQ. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EQ by lia. rewrite LpN_S.
 pose proof (LpN_lin P) as Hl. pose proof (P_ge ka K) as L. fold P in L.
 revert EQ. generalize (4 ^ Z.of_nat P). intros A EQ. lia.
Qed.
Lemma high_ceiling ka (K:(3<=ka)%nat) t :
 let P:=PK ka in
 4*t<=6*4^Z.of_nat P ->
 128*4^Z.of_nat P*t+PEc (S P) (KR P) true-psi (FE (PEof P) tE) 0 <
 3*4^Z.of_nat (PEof P).
Proof.
 intros P H.
 assert (E:4^Z.of_nat (PEof P)=256*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (PEof P)) with (Z.of_nat P+Z.of_nat P+4) by (unfold PEof;lia).
   rewrite !Z.pow_add_r by lia. change (4^4) with 256. ring. }
 assert (M:0<=4^Z.of_nat P) by (apply Z.pow_nonneg;lia).
 pose proof (ceiling P (szPL ka 0 K) 0 ltac:(pose proof (P_ge ka K);unfold P;lia) M) as B.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ M H) as R.
 rewrite E in B |- *. set (a:=4^Z.of_nat P) in *.
 replace (a*(4*t)) with (4*(a*t)) in R by ring.
 replace (a*(6*a)) with (6*(a*a)) in R by ring.
 replace (128*a*t) with (128*(a*t)) by ring. lia.
Qed.
