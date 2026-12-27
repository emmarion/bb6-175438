From Coq Require Import Arith Lia List.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition height x := Nat.max 2 (S (Nat.log2 x / 2)).
Definition band x h := 2<=h /\ x<4^h /\ (h=2 \/ 4^(h-1)<=x).
Lemma four_pow a : 4^a=2^(2*a).
Proof. rewrite Nat.pow_mul_r. reflexivity. Qed.
Theorem height_band x : band x (height x).
Proof.
 destruct (Nat.eq_dec x 0) as [->|H].
 - change (band 0 2). unfold band. cbn. lia.
 - destruct (Nat.log2_spec x ltac:(lia)) as [L U].
   set (n:=Nat.log2 x) in *. unfold band,height. fold n.
   pose proof (Nat.div_mod n 2 ltac:(lia)). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
   split;[lia|]. split.
   + rewrite four_pow. eapply Nat.lt_le_trans;[exact U|]. apply Nat.pow_le_mono_r;lia.
   + destruct (Nat.eq_dec (Nat.max 2 (S (n/2))) 2);[left;assumption|right].
     rewrite four_pow. eapply Nat.le_trans;[|exact L]. apply Nat.pow_le_mono_r;lia.
Qed.
Lemma band_order x a b : band x a -> band x b -> a<=b.
Proof.
 intros (A & L & [E|F]) (B & U & V);[lia|].
 destruct (le_dec a b);[assumption|].
 assert (4^b<=4^(a-1)) by (apply Nat.pow_le_mono_r;lia). lia.
Qed.
Lemma band_height x h : band x h -> height x=h.
Proof.
 intro B. apply Nat.le_antisymm;apply band_order with (x:=x);try exact B;apply height_band.
Qed.
Theorem height_tick x :
 height (x+1)=if Nat.eqb (x+1) (4^height x) then S (height x) else height x.
Proof.
 pose proof (height_band x) as (L & U & B).
 destruct (Nat.eqb_spec (x+1) (4^height x));apply band_height;unfold band.
 - rewrite Nat.pow_succ_r by lia. replace (S (height x)-1) with (height x) by lia. lia.
 - lia.
Qed.
Lemma height_div x : Nat.divide (4^height x) (x+1) <-> x+1=4^height x.
Proof.
 pose proof (height_band x) as (_ & U & _).
 split;[intros [[|k] E];nia|intro E;exists 1;lia].
Qed.
