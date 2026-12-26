From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e224_class lin3e27_geo lin3e92_inv lin3e227_relay lin3e259_block lin3e308_narrow lin3e308_gate lin3e308_clock lin3e309_factors lin3e308_last.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma value_factor ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 root_value ka A Q=magnify ka*(17*meter ka A Q*(5*Bq ka-1)).
Proof.
 intros K E. unfold root_value,currentR,balanceAt,meter,amount.
 rewrite factor_balance,vv_tok;try reflexivity;unfold expOK,largeExp in *;lia.
Qed.
Theorem value_orbit ka A Q a : (3<=ka)%nat -> (2<=A)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 root_value ka A (Q+a)=lam2^Z.of_nat a*root_value ka A Q.
Proof.
 intros K B E. induction a as [|a IH].
 - rewrite Nat.add_0_r, Nat2Z.inj_0, Z.pow_0_r,Z.mul_1_l. reflexivity.
 - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
   rewrite <- Z.mul_assoc, <- IH.
   rewrite !value_factor by (try exact K;apply forward_exp;assumption).
   rewrite Nat.add_succ_r, meter_step by (try assumption;apply forward_exp;assumption).
   unfold lam2. generalize (magnify ka), (meter ka A (Q+a)), (Bq ka). intros m y b. ring.
Qed.
