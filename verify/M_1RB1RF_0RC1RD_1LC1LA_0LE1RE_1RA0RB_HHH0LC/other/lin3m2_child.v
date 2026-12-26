From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m1_uchild.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d28_climb lin3d28_dd lin3d28_aend lin3d44_partial.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Theorem aend_u P (e : Z) Hc Pb rho k u : 1 <= P -> (0 <= Uout P + e)%Z -> ClimbOK P e Hc ->
  (clast P e Hc < 0)%Z -> (clast P e Hc mod 4 = 2)%Z -> DDOK (length Hc + P) (clast P e Hc) Pb rho k u ->
  exists nB, forall l K g r,
    cfgR (ls l K) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR Hc (Dd *> [S0]^^(4 + u + g) *> r))
      -[tm]->+ cfgR (ls l K) nB (enc (phiE Pb rho)) (tc tE *> [S0]^^g *> r).
Proof.
  intros HP HU HOK Hneg Hm HD.
  destruct (lin3m1_uchild.climb_casc_u Hc P (fresh P) e HP ltac:(unfold fresh; lia) ltac:(unfold Uout, fresh in *; lia) HOK)
    as (s1 & kC & G1 & Hs1 & HG1 & R1).
  destruct (lin3m1_uchild.aend_top_u (length Hc + P) s1 (clast P e Hc) Pb rho k u Hs1 ltac:(lia) Hneg Hm HD)
    as (kA & R2).
  exists (kA + (kC + 2)). intros l K g r.
  pose proof (R1 (ls l K) 2 (Z.to_nat (Uout P + e)) (Dd *> [S0]^^(4 + u + g) *> r) ltac:(unfold Uout, fresh in *; lia)) as R1'.
  eapply evstep_progress_trans; [exact R1'|]. exact (R2 (ls l K) (kC + 2) G1 g r HG1).
Qed.
