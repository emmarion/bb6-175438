From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m3_child lin3e19_cert lin3r13_psi lin3e19_land lin3e31_child lin3e68_cert.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem certW_dec P rho gbc Yg q0 Q s a1 m t2 k0 j : debB P = true -> certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebW P a1 m t2).
Proof.
  intros Hd H Hr Hg EY. destruct (debB_spec P Hd) as (Yd & Ed & EYd).
  exact (certW_ok P rho gbc Yg q0 Q s a1 m t2 k0 j _ Yd H Hr Hg EY Ed EYd).
Qed.
Local Open Scope Z_scope.
