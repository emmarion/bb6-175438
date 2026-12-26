From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e224_balance lin3e224_class lin3e35_kap lin3e37_lean lin3e38_cyc.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_product x y : Z.Odd x -> Z.Odd y -> Z.Odd (x*y).
Proof.
 intros [a A] [b B]. exists (2*a*b+a+b). rewrite A,B. ring.
Qed.
Lemma odd_power x n : Z.Odd x -> Z.Odd (x^Z.of_nat n).
Proof.
 intro H. induction n as [|n IH].
 - exists 0. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply odd_product;assumption.
Qed.
Lemma even_power e : 1<=e -> Z.Even (p2 e).
Proof.
 intro H. exists (2^(e-1)). rewrite p2_pow.
 replace e with (Z.succ (e-1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma odd_Bq ka : Z.Odd (5*Bq ka-1).
Proof.
 unfold Bq. cbv zeta. assert (P:0<=pK ka) by (unfold pK;lia).
 destruct (even_power (3*pK ka+7) ltac:(lia)) as [a A].
 destruct (even_power (2*pK ka+5) ltac:(lia)) as [b B].
 destruct (even_power (pK ka+2) ltac:(lia)) as [c C].
 exists (5*(15*a+3*b-c)-1). lia.
Qed.
Lemma odd_magnitude ka : Z.Odd (magnify ka).
Proof.
 assert (E:Z.Even (upperSlope ka)).
 { unfold upperSlope.
   exists (FFK ka*(266863875*AvK ka-1046525) - 1021*64*4^Z.of_nat (PK ka)+2). ring. }
 destruct E as [s E]. unfold magnify. apply odd_product;[exists 133955712;reflexivity|].
 exists (133955712+255*267911425*s). lia.
Qed.
Lemma odd_cut a b c : 0<=a -> Z.Odd c -> (2^b | c*2^a) -> b<=a.
Proof.
 intros A [k K] [u U]. destruct (Z_le_dec b a);[assumption|].
 replace b with ((b-a-1)+1+a) in U by lia.
 rewrite !Z.pow_add_r in U by lia.
 assert (E:c=2*(u*2^(b-a-1))).
 { apply (Z.mul_reg_r _ _ (2^a));[apply Z.pow_nonzero;lia|].
   rewrite U. change (2^1) with 2. ring. }
 lia.
Qed.
