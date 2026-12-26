From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition valuation (x b:Z) := 0<=b /\ exists a,rel_prime 2 a /\ x=2^b*a.
Lemma product_cost x y b c :
 valuation x b -> valuation y c -> valuation (x*y) (b+c).
Proof.
 intros (B & a & A & ->) (C & d & D & ->). split;[lia|].
 exists (a*d). split;[apply rel_prime_mult;assumption|]. rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma power_cost x b n :
 valuation x b -> 0<=n -> valuation (x^n) (b*n).
Proof.
 intros (B & a & A & ->) N. split;[nia|]. exists (a^n). split.
 - apply rel_prime_Zpower_r;assumption.
 - rewrite Z.pow_mul_l,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma multiplier_cost i : valuation (lamT i) (16*2^Z.of_nat i).
Proof.
 induction i as [|i IH].
 - split;[lia|]. exists 1042441. split;[apply Zgcd_1_rel_prime|];reflexivity.
 - change (valuation ((lamT i*muL (lamT i))^2) (16*2^Z.of_nat (S i))).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (16*(2*2^Z.of_nat i)) with ((16*2^Z.of_nat i+0)*2) by ring.
   apply power_cost;[apply product_cost;[exact IH|]|lia].
   split;[lia|]. exists (muL (lamT i)). split;[|ring].
   apply bezout_rel_prime. apply Bezout_intro with (2-2*lamT i) 1. unfold muL. ring.
Qed.
Lemma remove_cost a b x y k :
 valuation a b -> 0<=k -> (2^(b+k)|y) -> a*x=y -> (2^k|x).
Proof.
 intros (B & m & M & ->) K [n H] <-. rewrite Z.pow_add_r in H by lia.
 apply (Gauss _ m).
 - exists n. apply Z.mul_reg_l with (2^b);[apply Z.pow_nonzero;lia|].
   rewrite Z.mul_assoc,H. ring.
 - apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|apply rel_prime_sym;exact M].
Qed.
