From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_entry lin3e108_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp lin3m1_shed lin3d44_partial lin3s7_blk lin3e9_inv lin3e12_place lin3e82_word lin3e93_sweep lin3e107_cfold lin3e136_gap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma UKg_W0 p : 1 <= p -> (lin3e108_end.UKg p = 8 * Z.of_nat (Lp p) - 2 * Z.of_nat p - 2 - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro Hp. rewrite (lin3e108_end.UKg_gen p Hp). unfold lin3e9_inv.kap, W0. rewrite LpN_eq.
  pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
  replace (N.of_nat (Lp p) - 3)%N with (N.of_nat (Lp p - 3)) by lia. rewrite blkN_eq. lia.
Qed.
Theorem death_1 h q Iv W G : 2 <= q -> Rep (K1, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK K1 [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (dtr (q - 1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl K1 [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoff K1 h q Iv W G ltac:(discriminate) Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _). cbn [kT tlen tc length] in EX.
  exists X. split; [|lia].
  eapply evstep_progress_trans; [exact R1|].
  set (P := q - 1) in *. assert (HP : 1 <= P) by (unfold P; lia).
  destruct (W0_facts P HP) as (_ & HL0 & _ & EP0 & _).
  rewrite cfgK_P by discriminate. cbn [kT].
  assert (EP0' : regP [0] (W0 P) = enc (phiO P (2 * Lp P - 2))) by (rewrite EP0; reflexivity).
  rewrite EP0'.
  pose proof (UKg_W0 P HP) as EU. unfold lin3e108_end.UKg in EU.
  set (G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) in *.
  set (lb := ls l [2; X]).
  pose proof (train_free_x P (Z.of_nat G' - Uout P) G' lb [] [] 2 r HP (Forall_nil _) ltac:(lia) ltac:(unfold G'; lia)) as T.
  change (fresh P) with (2 * Lp P - 2) in T. cbn [app] in T.
  change (ls lb []) with lb in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd P HP) in T.
  change (fw [] (repeat Tp (S (6 * Lp P - 1)))) with (repeat Tp (S (6 * Lp P - 1))) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite !rs_rep in T. fold (dtr P) in T.
  pose proof (Lp_pos P) as HLp.
  replace (S (6 * Lp P - 1)) with (6 * Lp P) in T by lia.
  replace (Z.to_nat (Z.of_nat G' - Uout P - Kd P)) with (Z.to_nat (gdead q Iv)) in T by (unfold G'; lia).
  replace ([S1; S0] *> [S0] ^^ (6 * Lp P) *> [S0] *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (gdead q Iv) *> r))
    with ([S1] *> [S0] ^^ (6 * Lp P + 2) *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (gdead q Iv) *> r)) in T.
  { exact T. }
  rewrite zeros_r. replace (6 * Lp P + 2) with (S (S (6 * Lp P))) by lia. reflexivity.
Qed.
