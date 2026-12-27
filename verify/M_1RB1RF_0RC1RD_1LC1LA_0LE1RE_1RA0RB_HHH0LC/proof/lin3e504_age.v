From L3 Require Import e30_to_e40_chk.
From Coq Require Import Arith NArith ZArith Znumtheory Zpow_facts Lia List.
From L3 Require lin3e9_inv lin3e27_geo.
Import lin3e9_inv lin3e27_geo lin3e38_k2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition aged ka j x :=
 Nat.iter j (fun r=>muL lam2*r+4*kap2K ka) x.
Lemma aged_step ka x :
 (3<=ka)%nat ->
 ((muL lam2*x+4*kap2K ka) mod mZ (ka+5)=c2K ka <->
  x mod mZ (ka+5)=c2K ka).
Proof.
 intro K. set (M:=mZ (ka+5)). set (c:=c2K ka).
 assert (G:rel_prime M (muL lam2)).
 { unfold M,mZ. apply rel_prime_sym. apply rel_prime_Zpower_r; [lia|].
   apply Zgcd_1_rel_prime. reflexivity. }
 assert (H:M<>0) by (pose proof (mZ_pos (ka+5));unfold M;lia).
 assert (R:c mod M=c) by (unfold c,c2K,M;apply Z.mod_mod;exact H).
 pose proof (hres2_K ka K) as V. fold M c in V.
 apply Z.mod_divide in V;[|exact H]. destruct V as [t E].
 assert (F:muL lam2*x+4*kap2K ka=muL lam2*(x-c)+c+4*t*M)
   by (unfold muL;lia).
 rewrite F,Z.mod_add by exact H. split.
 - intro W.
   assert (U:(M | muL lam2*(x-c))).
   { pose proof (Z.div_mod (muL lam2*(x-c)+c) M H) as T.
     exists ((muL lam2*(x-c)+c)/M). rewrite W in T. lia. }
   apply (Gauss M (muL lam2)) in U;[|exact G].
   destruct U as [z B]. replace x with (c+z*M) by lia. rewrite Z.mod_add by exact H. exact R.
 - intro W. pose proof (Z.div_mod x M H) as T. rewrite W in T.
   replace (muL lam2*(x-c)+c) with (c+(muL lam2*(x/M))*M)
    by (replace (x-c) with (M*(x/M)) by lia;ring).
   rewrite Z.mod_add by exact H. exact R.
Qed.
Lemma aged_class ka j x :
 (3<=ka)%nat ->
 (aged ka j x mod mZ (ka+5)=c2K ka <-> x mod mZ (ka+5)=c2K ka).
Proof.
 intro K. induction j as [|j IH];[reflexivity|].
 change ((muL lam2*aged ka j x+4*kap2K ka) mod mZ (ka+5)=c2K ka <-> x mod mZ (ka+5)=c2K ka).
 rewrite aged_step by exact K. exact IH.
Qed.
Lemma age_law l k x : vL l k (muL l*x+4*k)=muL l*vL l k x.
Proof. unfold vL,muL. ring. Qed.
Lemma aged_mass ka j x :
 vL lam2 (kap2K ka) (aged ka j x) = muL lam2 ^ Z.of_nat j * vL lam2 (kap2K ka) x.
Proof.
 induction j as [|j IH];[change (vL lam2 (kap2K ka) x = 1 * vL lam2 (kap2K ka) x);ring|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (aged ka (S j) x) with (muL lam2*aged ka j x+4*kap2K ka) by reflexivity.
 rewrite <-Z.mul_assoc,<-IH. apply age_law.
Qed.
