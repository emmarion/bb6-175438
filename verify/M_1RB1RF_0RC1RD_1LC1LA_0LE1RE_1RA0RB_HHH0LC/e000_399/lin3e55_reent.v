From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d39_inst lin3m2_rcfg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d27_death lin3d28_climb lin3d32_rho lin3d32_climb lin3d42_bend lin3d44_partial lin3m2_reent lin3s2_train lin3m3_reent lin3m3_beven.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Theorem reent_run P G H0 H1 e st l0 r : (1 <= P)%nat -> reentChk P G H0 H1 = Some (e, st) ->
  e = (Z.of_N G - Uout P)%Z /\
  st = stepm (S P) (cstep P e (N.to_nat H0)) (N.to_nat H1) /\
  (0 <= Uout (S P) + st)%Z /\
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(N.to_nat G) *> trainR [N.to_nat H0; N.to_nat H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e (N.to_nat H0)]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + st)) *> r).
Proof.
  intros HP EC. unfold reentChk in EC.
  destruct (climbChk P ((Z.of_N G - UoN P) + lin3m2_rcfg.c1F P) [Z.of_N H0] (0%nat, [])) as [[[Pt ft] ot]|] eqn:EK;
    [|discriminate].
  destruct (Z.leb _ _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EC as <- <-.
  apply andb_prop in Eb as [Eb Hh]. apply andb_prop in Eb as [Hc Hev].
  apply Z.leb_le in Hc. apply Z.leb_le in Hh.
  rewrite lin3m2_rcfg.c1F_eq in EK by exact HP.
  rewrite !UoN_eq in *. rewrite TN_eq in Hc. rewrite <- (lin3d39_inst.cAN_eq (S P) ltac:(lia)), pw2_eq in Hh |- *.
  set (e := (Z.of_N G - Uout P)%Z) in *.
  assert (EK' : climbChk P (e + c1 P) (map Z.of_nat [N.to_nat H0]) (0%nat, []) = Some (Pt, ft, ot))
    by (cbn [map]; rewrite N_nat_Z; exact EK).
  destruct (climbChk_sound [N.to_nat H0] P e (0%nat, []) Pt ft ot HP EK') as (HC & _ & _).
  rewrite cstepN_eq in Hc, Hev, Hh |- * by exact HP.
  set (e1 := cstep P e (N.to_nat H0)) in *.
  assert (Est : stepZ (Uout (S P)) (cA (S P)) (2 ^ muZ (S P)) e1 H1 = stepm (S P) e1 (N.to_nat H1)).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in Hh |- *.
  assert (HT : TrainOK (S P) e1 [N.to_nat H1]) by (cbn [TrainOK]; repeat split; try assumption; lia).
  pose proof (reent_step_x P e (N.to_nat H0) (N.to_nat H1) l0 r HP ltac:(unfold e; lia) HC HT) as R.
  fold e1 in R.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  replace (N.to_nat G) with (Z.to_nat (Uout P + e)) by (unfold e; lia).
  exact R.
Qed.
Theorem beven_run P G H' e' st l0 n R : bevenChk P G H' = Some (e', st) ->
  exists p, P = S (S p) /\ (1 <= p)%nat /\ e' = (Z.of_N G - Uout P - Kturn (S p))%Z /\
    st = stepm (S p) e' (N.to_nat H') /\ (Kd (S p) <= st)%Z /\
    cfgR l0 n (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H') *> R) -[tm]->+
    l0 {{C}}> [S1;S0] *> rs (repeat Tp (S (mshedB P n)))
      ([S0] *> trainR (map S (mmem (S p) e' :: Mdeath (S p) 2))
         (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (st - Kd (S p))) *> R))).
Proof.
  intro EB. unfold bevenChk in EB.
  destruct (Nat.leb 3 P && _ && _ && _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EB as <- <-.
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with
  | H1 : Nat.leb 3 P = true, H2 : Z.leb 0 _ = true, H3 : Z.leb _ (- _) = true, H4 : Z.even _ = true,
    H5 : Z.leb 0 (_ + _) = true, H6 : Z.leb (lin3m2_rcfg.KdF _) _ = true |- _ =>
      apply Nat.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H5;
      apply Z.leb_le in H6; rename H1 into H3P, H2 into Hroom, H3 into Hc, H4 into Hev, H5 into Hh, H6 into HKd
  end.
  destruct (ex_intro (fun p => P = S (S p)) (P - 2)%nat ltac:(lia)) as [p EP]. subst P.
  replace (S (S p) - 1)%nat with (S p) in * by lia.
  rewrite lin3m2_rcfg.KturnF_eq, !UoN_eq, TN_eq, lin3m2_rcfg.KdF_eq, <- (lin3d39_inst.cAN_eq (S p) ltac:(lia)),
    pw2_eq in *.
  set (e := (Z.of_N G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  assert (Est : stepZ (Uout (S p)) (cA (S p)) (2 ^ muZ (S p)) e H' = stepm (S p) e (N.to_nat H')).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in *.
  pose proof (beven_end p l0 n (N.to_nat G) (N.to_nat H') R ltac:(lia) ltac:(unfold e in Hroom; lia)) as R1.
  rewrite N_nat_Z in R1. fold e in R1.
  specialize (R1 ltac:(cbn [TrainOK]; repeat split; try assumption; lia) HKd).
  exists p. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HKd|].
  exact R1.
Qed.
