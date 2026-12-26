From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_int.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e35_cst lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e134_inst lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition broad k g := p4 (P0K k) <= Z.of_N g <= 64*p4 (PK k).
Definition mark k i j := Z.to_N (tokJ k i j-2).
Lemma large_scale k : (3<=k)%nat ->
 (211<=P0K k)%nat /\ 64<=p4 (P0K k) <= p4 (PK k).
Proof.
 intro K. pose proof (p_big k K) as A. unfold pK in A.
 split;[lia|]. rewrite !p4_eq. change 64 with (4^3).
 split; apply Z.pow_le_mono_r;unfold PK;lia.
Qed.
Lemma last_gap k : (3<=k)%nat ->
 broad k (L6K k) /\ rN (L6K k)=2%nat.
Proof.
 intro K. split;[|apply six_res]. unfold broad. rewrite N2Z.inj_mul,LpF_eq.
 change (Z.of_N 6) with 6. pose proof (large_scale k K) as (_ & A & B).
 pose proof (pow4_L (PK k)) as E. rewrite <-p4_eq,p4S' in E. lia.
Qed.
Theorem mark_price k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 capK k<=tokJ k i j ->
 broad k (mark k i j) /\ rN (mark k i j)=1%nat.
Proof.
 intros K J E T.
 pose proof (tok_ub k K i j J E) as U.
 rewrite <- (KRv_eq k K),KR_K in U by exact K.
 rewrite capK_L in T by exact K.
 pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,p4S' in D.
 pose proof (large_scale k K) as (_ & A & B).
 unfold mark,broad. split.
 - rewrite Z2N.id by lia. lia.
 - pose proof (gap_m4a k i j J E). unfold rN.
   apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact H.
Qed.
