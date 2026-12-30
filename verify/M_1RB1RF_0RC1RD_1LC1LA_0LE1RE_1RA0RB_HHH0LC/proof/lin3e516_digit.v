From Coq Require Import Arith ZArith Lia Znumtheory Zpow_facts.
From L3 Require Import e39_to_w48_pow lin3e9_inv lin3e27_geo lin3e35_kap e37_to_e127_toti.
Import lin3e39_inst lin3e504_age lin3e38_k2.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* Measure x from the fixed residue cT.  The multiplier l-1 is odd,
   so scaled mass and scaled distance give equivalent congruences. *)
Lemma centered ka i h a x y : (3<=ka)%nat -> (2*S h<=PbK ka)%nat ->
 let l:=lamT i in let k:=kapT ka i in
 ((mZ h | a*vL l k x+(l-1)*y) <-> (mZ h | a*(x-cT ka i)+y)).
Proof.
 intros K H l k. set (c:=cT ka i).
 assert (D:(mZ h | a*(k+(l-1)*c))).
 { apply Z.divide_mul_r,Z.mod_divide;[pose proof (mZ_pos h);lia|exact (res_tower ka h i K H)]. }
 replace (a*vL l k x+(l-1)*y) with (a*(k+(l-1)*c)+(l-1)*(a*(x-c)+y)) by (unfold vL;ring).
 split.
 - intro B. apply (Gauss _ (l-1));[exact (Z.divide_add_cancel_r _ _ _ D B)|].
   apply rel_prime_sym,rel_prime_Zpower_r;[lia|].
   destruct (lin3e579_speed.lam_four i) as [q E]. unfold l. rewrite E.
   apply bezout_rel_prime. apply (Bezout_intro _ _ _ (-1) q). ring.
 - intro B. apply Z.divide_add_r;[exact D|apply Z.divide_mul_r;exact B].
Qed.
Lemma tower_class ka i h x : (3<=ka)%nat -> (2*S h<=PbK ka)%nat ->
 ((mZ h | vL (lamT i) (kapT ka i) x) <-> x mod mZ h=cT ka i mod mZ h).
Proof.
 intros K H. pose proof (centered ka i h 1 x 0 K H) as E. cbv zeta in E.
 rewrite Z.mul_0_r,!Z.add_0_r,!Z.mul_1_l in E. rewrite E. split.
 - intros [q Q]. replace x with (cT ka i+q*mZ h) by lia. apply Z_mod_plus_full.
 - intro C. apply Z.mod_divide;[pose proof (mZ_pos h);lia|].
   rewrite Zminus_mod,C,Z.sub_diag. apply Zmod_0_l.
Qed.
Lemma root_class ka x : (3<=ka)%nat ->
 ((mZ (ka+5) | vL lam2 (kap2K ka) x) <-> x mod mZ (ka+5)=c2K ka).
Proof.
 intro K. apply (tower_class ka 0 _ _ K).
 unfold PbK,P0K,lK. pose proof (lin3e35_kap.LpN_lin (ka-1)). lia.
Qed.
Lemma aged_class ka j x :
 (3<=ka)%nat ->
 (aged ka j x mod mZ (ka+5)=c2K ka <-> x mod mZ (ka+5)=c2K ka).
Proof.
 intro K. rewrite <-!root_class,aged_mass by exact K. split.
 - intro D. apply (Gauss _ (muL lam2^Z.of_nat j));[exact D|].
   apply rel_prime_Zpower_r;[lia|]. apply rel_prime_sym,rel_prime_Zpower_r;[lia|].
   apply Zgcd_1_rel_prime. reflexivity.
 - apply Z.divide_mul_r.
Qed.
