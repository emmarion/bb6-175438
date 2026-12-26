From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e606_gate lin3e608_term lin3e84_seq lin3e606_map.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exitDigit (bare:bool) (d:nat) := (d+(if bare then 2 else 3)) mod 4.
Definition chargeDigit (t:Z) := Z.to_nat (t mod 4).
Lemma mark_digit m bare t :
 nextMark bare t (tAS m) = exitDigit bare (chargeDigit t).
Proof.
 rewrite next_finite,offset_three. unfold nextMark,exitDigit,chargeDigit.
 pose proof (Z.mod_pos_bound t 4 ltac:(lia)).
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Nat2Z.inj_add. destruct bare;lia.
Qed.
