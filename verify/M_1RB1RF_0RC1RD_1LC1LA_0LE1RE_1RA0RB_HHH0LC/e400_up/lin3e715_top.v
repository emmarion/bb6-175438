From L3 Require lin3e134_tok lin3e224_balance lin3e224_class lin3e224_guard lin3e227_relay lin3e309_factors lin3e309_rate lin3e38_l1c lin3e38_sz lin3e525_plan lin3e547_product lin3e83_law lin3e92_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e309_rate lin3e83_law lin3e134_tok lin3e38_sz lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard lin3e92_inv lin3e227_relay lin3e309_factors lin3e547_product lin3e525_plan.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K.
Lemma ceiling_magnification a s : 1000000<=a ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 267911425*(267911425+255*267911425*s)<=2^110*a^3.
Proof.
 intros A ->. assert (H:a*a<=a*a*a) by nia. nia.
Qed.
Lemma ceiling_token x : 1024<=x ->
 17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1)<=3*2^16*x^3.
Proof. intro H. assert (D:x*x<=x*x*x) by nia. nia. Qed.
Lemma ceiling_cubic ka : (3<=ka)%nat ->
 17*(5*Bq ka-1)<=3*2^16*base_power ka^3.
Proof.
 intro K. unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)), (Z.mul_comm 2 (pK ka)), !Z.pow_mul_r by lia.
 replace (2^pK ka*2^2) with (4*2^pK ka) by ring.
 replace ((2^pK ka)^2*2^5) with (32*(2^pK ka)^2) by ring.
 replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring.
 apply ceiling_token. exact (proj1 (lin3e134_tok.A_big ka K)).
Qed.
Lemma ceiling_normal x a Y M T : 1024<=x -> a=16*x^4 -> 0<Y ->
 0<=M<=2^110*a^3 -> 0<=T<=3*2^16*x^3 ->
 M*T*Y*x<=3*2^106*Y*(65536*a^4).
Proof.
 intros B A P [M0 M1] [T0 T1].
 transitivity (2^110*a^3*(3*2^16*x^3)*Y*x).
 - apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;[lia|].
   apply Z.mul_le_mono_nonneg;lia.
 - rewrite A. apply Z.eq_le_incl. ring.
Qed.
Lemma start_ceiling ka : (6<=ka)%nat ->
 startMass ka*base_power ka<=3*2^106*Yq ka 20 5*root_power ka.
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass,root_power. rewrite amount_at. unfold balanceAt. change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F),raised_power.
 replace (magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)))
  with (magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5) by ring.
 apply ceiling_normal.
 - exact (proj1 (lin3e134_tok.A_big ka K)).
 - apply base_four.
 - apply lin3e92_inv.Yq_pos;auto;lia.
 - unfold magnify,upperSlope. rewrite (FF_A ka K).
   pose proof (lin3e38_sz.A_big _ (lin3e38_sz.regP ka K)) as H0.
   split;[|apply ceiling_magnification;auto].
   refine (Z.le_trans _ _ _ _ (proj1 (magnification _ _ H0 eq_refl))).
   apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - split;[|exact (ceiling_cubic _ K)].
   refine (Z.le_trans _ _ _ _ (proj1 (cubic_factor _ K))).
   apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold base_power;pose proof (proj1 (lin3e134_tok.A_big ka K));lia].
Qed.
