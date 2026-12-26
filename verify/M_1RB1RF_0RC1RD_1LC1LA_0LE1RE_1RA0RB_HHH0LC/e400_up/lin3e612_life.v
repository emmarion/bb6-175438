From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_blife lin3t_round lin3k_phi lin3b1_jump lin3e136_gap lin3e136_d1 lin3e82_word lin3e108_end lin3d27_death lin3c1_entry lin3d25_comp.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma level_cost_one q s c : 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) t1 = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), t1, c) ->
  usedF (FO q t1) s s + usedEnd (FO q t1) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq Hs HR.
  assert (HF : famOK (FO q t1)) by (right; reflexivity).
  pose proof (usedF_eq (FO q t1) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q t1)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q t1) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Lemma enough_child p : 1<=p ->
 (Uout p + Kd p + Z.of_nat (clO p (2*Lp p-2))=8*Z.of_nat (Lp p)+4*Z.of_nat p+9)%Z.
Proof.
 intro P. destruct (W0_facts p P) as (_ & L & _ & E & _).
 pose proof (lin3e136_d1.UKg_W0 p P) as U. unfold UKg in U.
 assert (C:regP [0] (W0 p)=enc (phiO p (2*Lp p-2))) by (rewrite E;reflexivity).
 unfold clO. rewrite <-C, (rl_regP [0] (W0 p) eq_refl), L. cbn [hc]. lia.
Qed.
