(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e184_to_e227_upper e227_to_e335_child e308_clock_to_five e308_factor_to_test e30_to_e40_chk e83_to_e89_tokj e89_to_e701_range.
From L3 Require lin3e309_normalize lin3e309_rate.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e309_factors.
Import lin3e309_rate lin3e309_normalize lin3e83_law lin3e134_tok lin3e35_kap lin3e38_sz lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard
 lin3e223_place lin3e38_k2 lin3e27_geo lin3e92_inv lin3e227_relay lin3e259_block lin3e308_narrow lin3e308_gate.
Definition base_power ka := 2^pK ka.
Definition root_power ka := 4^Z.of_nat (upperP ka).
Definition root_value ka A Q := vL lam2 (kap2K ka) (currentR ka A Q).
Lemma cubic_factor ka : (3<=ka)%nat ->
 2^17*base_power ka^3<=17*(5*Bq ka-1)<=2^18*base_power ka^3.
Proof.
 intro K. unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)), (Z.mul_comm 2 (pK ka)), !Z.pow_mul_r by lia.
 replace (2^pK ka*2^2) with (4*2^pK ka) by ring.
 replace ((2^pK ka)^2*2^5) with (32*(2^pK ka)^2) by ring.
 replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring.
 apply token_factor. exact (proj1 (lin3e134_tok.A_big ka K)).
Qed.
Lemma base_four ka : 4^Z.of_nat (PK ka)=16*base_power ka^4.
Proof.
 rewrite lin3e134_tok.pow4_2 by lia. unfold base_power.
 replace (2*Z.of_nat (PK ka)) with (4+pK ka*4) by (unfold PK,pK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by (unfold pK;lia). reflexivity.
Qed.
Theorem root_ratio ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 2^105*meter ka A Q*root_power ka<=root_value ka A Q*base_power ka<=
 2^109*meter ka A Q*root_power ka.
Proof.
 intros K E. set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *.
 assert (F:expOK i (2+t)) by (unfold expOK,largeExp in *;lia).
 unfold root_value,currentR,balanceAt,root_power,meter,amount. fold i t.
 rewrite factor_balance,(vv_tok ka K i (2+t) ltac:(lia) F),raised_power.
 replace (magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)))
  with (magnify ka*(17*(5*Bq ka-1))*Yq ka i (2+t)) by ring.
 apply normalized.
 - exact (proj1 (lin3e134_tok.A_big ka K)).
 - apply base_four.
 - apply lin3e92_inv.Yq_pos;auto;lia.
 - unfold magnify. apply magnification.
   + exact (lin3e38_sz.A_big _ (lin3e38_sz.regP ka K)).
   + unfold upperSlope. rewrite (FF_A ka K). reflexivity.
 - exact (cubic_factor _ K).
Qed.
End lin3e309_factors.

Module lin3e309_numbers.
Import lin3e27_geo lin3e308_narrow lin3e309_factors.
Lemma marker_ratio :
 2^207*lam2^104<=muL lam2^104 /\ muL lam2^104<=2^208*lam2^104.
Proof. split;apply Z.leb_le;(lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma before_price : 2^300*meter 5 8 195<=base_power 5.
Proof. apply Z.leb_le;(lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma after_price : base_power 5<=2^270*meter 5 8 196.
Proof. apply Z.leb_le;(lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
End lin3e309_numbers.
