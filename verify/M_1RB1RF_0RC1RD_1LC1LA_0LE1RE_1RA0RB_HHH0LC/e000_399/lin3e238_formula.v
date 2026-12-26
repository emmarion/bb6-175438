From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e237_cycle lin3e237_affine lin3e237_amount lin3e238_poly lin3e39_sz lin3e42_fast lin3e38_sz lin3e35_hcr lin3e37_lean lin3e38_cyc lin3e224_guard lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cost_const ka :
 (3<=ka)%nat -> let P:=upperP ka in
 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros K P. destruct (regA_PL ka 1 K) as (R & S0a & T).
 pose proof (CON_R P R S0a T) as C.
 assert (D:4^Z.of_nat (S (2*P+4))=4*4^Z.of_nat (S (2*P+3))).
 { replace (2*P+4)%nat with (S (2*P+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S P)), fourS, p4_eq in C. lia.
Qed.
Definition amount3 a p u k :=
 18*p+17-64*a+linear3 u k+slope3 a*(weight3*vL lam2 k u).
Lemma budget_eq ka u : (3<=ka)%nat ->
 let P:=upperP ka in
 budget3 ka u=amount3 (4^Z.of_nat P) (Z.of_nat P) u (kap2K ka).
Proof.
 intros K P. pose proof (cost_delta ka u (next3 ka u)) as D.
 rewrite delta3 in D. fold P in D.
 pose proof (cost_sum ka u) as E. fold P in E.
 pose proof (cost_const ka K) as F. cbv zeta in F. fold P in F.
 unfold budget3. set (x:=amount3 _ _ _ _).
 assert (H:give3 ka u+60+cost3 ka (next3 ka u)=x*15).
 { unfold x,amount3. rewrite <- Z.mul_assoc in D. lia. }
 rewrite H,Z.div_mul by lia. reflexivity.
Qed.
Lemma kap_positive ka : (3<=ka)%nat -> 1<=kap2K ka.
Proof.
 intro K.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka) 0) as H.
 fold (kap2K ka) in H.
 pose proof (compact_con ka K) as F. pose proof (hcr0_K ka K) as R.
 pose proof (regP ka K) as J.
 pose proof (A_big _ J). pose proof (n_A _ J). lia.
Qed.
