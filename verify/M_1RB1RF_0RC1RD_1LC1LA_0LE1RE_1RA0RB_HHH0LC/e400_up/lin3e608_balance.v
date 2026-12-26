From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e105_tw lin3e107_cfold lin3e136_dv lin3e82_word lin3e15_psi lin3e17_any lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cancel_head h W P :
 okG W -> length W=P -> (h<=1)%nat -> (2<=P)%nat ->
 4+3*Z.of_N (sOf h P W)-Z.of_nat (cl KV [h] W)-Eh [h] W =
 p4 (S P)-4*Z.of_nat P-1.
Proof.
 intros A L H B. destruct (okG_blk W A) as (F & _).
 pose proof (idx3 W F) as X. rewrite Ew_Ev,L in X.
 pose proof (LpN3 P). rewrite cl_V by
  (try (cbn [hok];apply Nat.leb_le;lia);intro J;rewrite J in L;cbn in L;lia).
 change (hc [h]) with (3+h)%nat.
 unfold Eh,sOf,hv. rewrite p4_eq,L.
 destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb];lia.
Qed.
