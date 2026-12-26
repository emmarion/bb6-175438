From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e9_inv lin3e33_lean lin3e38_cyc lin3e35_hcr lin3e223_cycle lin3e38_k2 lin3e32_scal lin3e224_balance.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e18_geo lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition balanced ka x := upperBalance ka x (T4 (crK ka) x).
Definition magnify ka := 267911425*(267911425+255*267911425*upperSlope ka).
Lemma step_delta c x : T4 c x - x=267911425*vv c x.
Proof. unfold T4. rewrite !reOf_val. unfold vv. ring. Qed.
Lemma cycle_shift ka i t :
 (3<=ka)%nat -> gates ka i t ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K ((_ & V & _) & _).
 replace (2+t)%nat with (S t+1)%nat by lia.
 replace (2+S (S t))%nat with (S t+3)%nat by lia.
 symmetry. apply (T4_C ka K);[lia|unfold valOKh,expOK in *;lia].
Qed.
Lemma factor_balance ka x :
 vL lam2 (kap2K ka) (balanced ka x)=magnify ka*vv (crK ka) x.
Proof.
 unfold vL. rewrite Z.add_comm, Z.mul_comm.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)
   (balanced ka x)) as H.
 fold (kap2K ka) in H. rewrite Z.mul_comm. rewrite H.
 unfold balanced,upperBalance,upperBase,magnify. rewrite step_delta.
 unfold vv. generalize (CONK ka),(crK ka),(upperSlope ka). intros C c a. ring.
Qed.
Definition largeExp ka i t := 2*Z.of_nat (ka+5)+2<=4*Z.of_nat i-6-8*Z.of_nat t.
Lemma upper_class ka i t :
 (3<=ka)%nat -> largeExp ka i t ->
 balanced ka (remT ka i (2+t)) mod mZ (ka+5)=c2K ka.
Proof.
 intros K E. unfold largeExp in E.
 pose proof (factor_balance ka (remT ka i (2+t))) as B.
 rewrite (vv_tok ka K) in B by (unfold expOK;lia).
 pose proof (hres2_K ka K) as R.
 assert (P:0<mZ (ka+5)) by apply mZ_pos.
 apply Z.mod_divide in R;[|lia].
 apply div_mod_eq;[exact P| |unfold c2K;apply Z.mod_mod;lia].
 apply (Gauss _ (lam2-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
     apply Zgcd_1_rel_prime. reflexivity. }
 rewrite Z.mul_sub_distr_l.
 replace ((lam2-1)*balanced ka (remT ka i (2+t))-(lam2-1)*c2K ka)
   with (vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))-
    (kap2K ka+(lam2-1)*c2K ka)) by (unfold vL;lia).
 rewrite B. apply Z.divide_sub_r;[|exact R].
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. lia.
Qed.
