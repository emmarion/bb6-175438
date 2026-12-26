From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e134_tok lin3e38_k2 lin3e38_fin lin3e27_geo lin3e259_block lin3e305_room lin3e309_factors lin3e309_numbers lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition root_limit ka := vL lam2 (kap2K ka) (M2K ka+1).
Lemma root_room ka : (3<=ka)%nat ->
 2^32*root_power ka<root_limit ka.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka 1 K))) as W.
 change (2*D02K ka<=root_power ka) in W.
 pose proof (kap_all ka 0 K) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (P:1<=D02K ka) by (unfold D02K;lia).
 unfold root_limit,vL,lam2. rewrite E. lia.
Qed.
Lemma root_cap ka A Q : 0<=currentR ka A Q ->
 root_limit ka<=2^36*root_power ka+root_value ka A Q.
Proof.
 intro H. assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (P:1<=D02K ka) by (unfold D02K;lia).
 assert (W:0<root_power ka) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 unfold root_limit,root_value,vL,lam2. rewrite E. lia.
Qed.
Lemma small_mark n : 0<=n<=104 -> muL lam2^n<=2^208*lam2^n.
Proof.
 intro N. transitivity ((4*lam2)^n).
 - apply Z.pow_le_mono_l; unfold muL,lam2;lia.
 - rewrite Z.pow_mul_l by lia. apply Z.mul_le_mono_nonneg_r.
   + apply Z.pow_nonneg;unfold lam2;lia.
   + rewrite lin3e134_tok.pow4_2 by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma large_mark n : 104<=n -> 2^207*lam2^n<=muL lam2^n.
Proof.
 intro L. replace n with (104+(n-104)) by lia.
 rewrite !Z.pow_add_r by lia. rewrite Z.mul_assoc.
 apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold lam2;lia.
 - exact (proj1 marker_ratio).
 - apply Z.pow_nonneg;unfold lam2;lia.
 - apply Z.pow_le_mono_l;unfold muL,lam2;lia.
Qed.
