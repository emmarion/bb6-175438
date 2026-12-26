From L3 Require lin3e493_match lin3e580_digit lin3e581_range lin3e591_adjust lin3e592_base lin3e592_limit lin3e592_space lin3e93_sweep.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_base lin3e592_limit lin3e493_match lin3e591_adjust lin3e581_range lin3e592_space lin3e580_digit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma shifted_last x y f t :
 (3<=t)%nat -> (p4 t|f) -> 15*(x-y)=f -> x mod 64=y mod 64.
Proof.
 intros T F H. destruct (Z.divide_trans _ _ _ (quad_div _ _ T) F) as [q Q].
 symmetry. exact (cancel15 2 x y q (eq_trans H Q)).
Qed.
Lemma child_suffix k z u :
 let x:=correctedHit k z u in x mod 64=43 \/ x mod 64=11.
Proof.
 intro x. pose proof (base_room z u) as B.
 rewrite (shifted_last x _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (pair_div z u)) (pair_shape k z u)).
 unfold bill. rewrite target_digit. destruct z;[left|right];reflexivity.
Qed.
