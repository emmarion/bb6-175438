From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3c3_marker lin3d16_comp lin3d25_comp lin3d26_debris lin3d44_partial.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
From L3 Require Import lin3m1_shed.
Local Open Scope nat_scope.
Theorem comp_even_x P (e : Z) G H h l0 r : 1 <= P -> (e <= - Tthr P)%Z -> Z.even e = true ->
  Z.of_nat G = (Uout P + e)%Z -> Z.of_nat H = Hblank P e 0 h ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + Z.to_nat (mE P e)]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hc Hev HG HH. pose proof (Lp_ge5 P HP) as HL.
  destruct (comp_exact_even P (fresh P) e l0 2 h r HP ltac:(unfold fresh; lia) ltac:(unfold Uout, fresh in *; lia) Hc Hev)
    as (G' & H' & m & HG' & HH' & Hrun & Hm).
  assert (EG : G' = G) by (unfold Uout, fresh in *; lia). subst G'.
  assert (EH : H' = H) by lia. subst H'.
  assert (Em : m = Z.to_nat (mE P e)).
  { pose proof (kap_eq P HP) as K. unfold mE. unfold fresh in Hm. lia. }
  subst m. rewrite shed_base_ls in Hrun. exact Hrun.
Qed.
