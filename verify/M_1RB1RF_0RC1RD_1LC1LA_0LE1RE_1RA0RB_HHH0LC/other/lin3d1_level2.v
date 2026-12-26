From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3c7_ovf lin3d1_sim6 lin3d1_cycle lin3d1_left.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma q_eqb_eq a b : q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Definition cfg_neqb (c c' : rcfg) : bool :=
  let '(q, LL, s, RR) := c in let '(q', LL', s', RR') := c' in
  q_eqb q q' && sym_eqb s s' && run_eqb (napp LL []) (napp LL' []) && run_eqb (napp RR []) (napp RR' []).
Lemma cfg_neqb_den c c' r : cfg_neqb c c' = true -> denoteF c r = denoteF c' r.
Proof.
  destruct c as [[[q LL] s] RR], c' as [[[q' LL'] s'] RR']. cbn [cfg_neqb]. intro H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply q_eqb_eq in H1. apply sym_eqb_true in H2. subst.
  rewrite !denoteF_eq, (norm_den LL LL' 0inf H3), (norm_den RR RR' r H4). reflexivity.
Qed.
Definition VD : list rt := concat (repeat [T1; T0] 26) ++ [T1; T1; T1; T1; T0; T0; T0].
Definition bstar : N := 732585528702988010%N.
Definition Wstar : N := 732585528218685800%N.
Definition gD : N := 732585528218685682%N.
Definition BarrD : rcfg := lm_out [] 156 XP t1 (RR0B ++ [(S0, bstar)] ++ rle_cells ([1;1;1;1;1;1;1] ++ flat VD)).
Lemma phaseA_check : cfg_neqb (fst (sim6 2234 (EAout Wstar))) BarrD = true /\ (1 <=? snd (sim6 2234 (EAout Wstar)))%N = true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem phaseA r : denoteF (EAout Wstar) r -[tm]->+ denoteF BarrD r.
Proof.
  destruct phaseA_check as [H1 H2]. destruct (sim6 2234 (EAout Wstar)) as [c' n] eqn:E. cbn [fst snd] in *.
  apply N.leb_le in H2. rewrite <- (cfg_neqb_den c' BarrD r H1). exact (sim6_plus _ _ _ _ E H2 r).
Qed.
Lemma XA_eq r : denoteF (EAout Wstar) r = cfgR (ls 0inf (map N.to_nat KA_N)) (N.to_nat nA) XA (tc tE *> [0]^^(N.to_nat Wstar) *> r).
Proof.
  unfold EAout. rewrite lm_out_denF. cbn [den].
  rewrite <- (app_nil_r (stack_runsN KA_N)), stack_runsN_den. reflexivity.
Qed.
Lemma den_single (n : N) x : den [(S0, n)] x = [0]^^(N.to_nat n) *> x.
Proof. reflexivity. Qed.
Lemma Eb : N.to_nat bstar = N.to_nat 484302324 + (N.to_nat gD + 4).
Proof. rewrite <- (to_nat_add_small gD 4), <- N2Nat.inj_add. reflexivity. Qed.
Lemma BarrD_eq r : denoteF BarrD r =
  denoteF (lm_out [] 156 XP t1 RR0B) ([0]^^(N.to_nat 484302324) *> [0]^^(N.to_nat gD + 4) *> ([1;1;1;1;1;1;1] ++ flat VD) *> r).
Proof.
  unfold BarrD. rewrite !lm_out_denF. rewrite den_app.
  rewrite den_app, den_single, rle_cells_den, Eb, zeros_split. reflexivity.
Qed.
