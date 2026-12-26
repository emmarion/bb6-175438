From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep lin3e608_map.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sweepDigit (bare:bool) totalDigit counterDebt :=
 exitDigit bare ((totalDigit+4-counterDebt) mod 4).
Lemma finite_charge total I :
 chargeDigit (Z.of_nat total+I)=(total mod 4+4-bres I) mod 4.
Proof.
 destruct (bres_spec I) as (d & D & B). unfold chargeDigit.
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod. rewrite Nat2Z.inj_sub by lia.
 rewrite !Nat2Z.inj_add,Nat2Z.inj_mod. lia.
Qed.
