From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e252_cycle lin3e39_sz lin3e252_link lin3e252_amount lin3e252_poly lin3e238_formula lin3e42_fast lin3e38_sz lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cost_const4 ka :
 (3<=ka)%nat -> let P:=front3 ka in
 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros K P. destruct (regA_PL ka 2 K) as (R & S0a & T).
 pose proof (CON_R P R S0a T) as C.
 assert (D:4^Z.of_nat (S (2*P+4))=4*4^Z.of_nat (S (2*P+3))).
 { replace (2*P+4)%nat with (S (2*P+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S P)), fourS, p4_eq in C. lia.
Qed.
Definition amount4 a p u k :=
 18*p+17-64*a+linear4 u k+slope4 a*(weight4*vL lam3 k u).
Lemma budget4_eq ka u : (3<=ka)%nat ->
 let P:=front3 ka in
 budget4 ka u=amount4 (4^Z.of_nat P) (Z.of_nat P) u (kap3K ka).
Proof.
 intros K P. pose proof (cost4_delta ka u (next4 ka u)) as D.
 rewrite delta4 in D. fold P in D.
 pose proof (cost4_sum ka u) as E. fold P in E.
 pose proof (cost_const4 ka K) as F. cbv zeta in F. fold P in F.
 unfold budget4. set (x:=amount4 _ _ _ _).
 assert (H:give4 ka u+60+cost4 ka (next4 ka u)=x*15).
 { unfold x,amount4. rewrite <- Z.mul_assoc in D. lia. }
 rewrite H,Z.div_mul by lia. reflexivity.
Qed.
Lemma kap3_positive ka : (3<=ka)%nat -> 1<=kap3K ka.
Proof.
 intro K. rewrite kap3K_eq.
 pose proof (kapLv_form lam2 (kap2K ka) (upperP ka) 0) as E.
 pose proof (kap_positive ka K).
 pose proof (cost_const ka K) as D. cbv zeta in D.
 pose proof (regA_PL ka 1 K) as (R & _). change (RegSz (upperP ka)) in R.
 pose proof (A_big _ R). pose proof (n_A _ R).
 fold (upperP ka). unfold lamNext,muL,lam2 in E. unfold lam2. lia.
Qed.
