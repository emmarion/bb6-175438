From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e209_supply.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma budgetV n y : (p4 (S (sizeV (t0 n)))<=Z.of_nat y)%Z ->
  (4*power (tsize (P0K (S (S n)+2)))<=Z.of_nat y)%Z.
Proof.
 intro H. eapply Z.le_trans;[|exact H].
 unfold power. rewrite <-p4S, p4_eq. apply Z.pow_le_mono_r;[lia|].
 destruct (sizes n) as (A & B & _). unfold tsize,sizeV,wide in *. lia.
Qed.
