From BusyCoq Require BB62 Helper.
From L3 Require lin3d39_inst lin3e0_fastphi lin3e1b_fastphi2 lin3m2_rcfg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d16_comp lin3d25_comp lin3d25_train lin3d25_window lin3d28_climb lin3d32_rho lin3d32_climb lin3d44_partial lin3m2_reent lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s2_train.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition FcN (Q : nat) : Z :=
  (9 + lin3d39_inst.betaN Q - Z.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 (FO (S Q) t1) 0)))%Z.
Lemma FcN_eq Q : (1 <= Q)%nat -> FcN Q = Fc Q.
Proof.
  intro HQ. unfold FcN, Fc. rewrite <- (lin3d39_inst.betaN_eq Q HQ).
  rewrite lin3e1b_fastphi2.phiFNW2_eq. change 0%N with (N.of_nat 0). rewrite phiFN_eq.
  unfold cellsP, cellsF, encF. reflexivity.
Qed.
Definition cstepN (P : nat) (e : Z) (H0 : N) : Z := (4 * e + Z.of_N H0 - lin3d39_inst.betaN P)%Z.
Lemma cstepN_eq P e H0 : (1 <= P)%nat -> cstepN P e H0 = cstep P e (N.to_nat H0).
Proof. intro HP. unfold cstepN, cstep. rewrite <- (lin3d39_inst.betaN_eq P HP), N_nat_Z. reflexivity. Qed.
Definition mReN (P : nat) (Dg : list nat) (e : Z) (H0 : N) : Z :=
  (Z.of_nat (rl (enc Dg)) + (UoN P + e) + 12 + Z.of_nat (tlen t1) +
   (- 4 * e + lin3d39_inst.betaN P - 4) - 3 * cstepN P e H0 + FcN (S P))%Z.
Lemma mReN_eq P e H0 : (1 <= P)%nat -> mReN P (phiO P (2 * Lp P - 2)) e H0 = mReZ P e (N.to_nat H0).
Proof.
  intro HP. unfold mReN, mReZ. rewrite UoN_eq, cstepN_eq, FcN_eq, <- (lin3d39_inst.betaN_eq P HP) by lia.
  unfold fresh. reflexivity.
Qed.
Definition reentChk (P : nat) (G H0 H1 : N) : option (Z * Z) :=
  let e := (Z.of_N G - UoN P)%Z in
  match climbChk P (e + lin3m2_rcfg.c1F P) [Z.of_N H0] (0%nat, []) with
  | Some _ =>
    let e1 := cstepN P e H0 in
    let st := stepZ (UoN (S P)) (lin3d39_inst.cAN (S P)) (pw2 (S P)) e1 H1 in
    if (Z.leb e1 (- TN (S P)) && Z.even e1 && Z.leb 0 (st + UoN (S P)))%bool then Some (e, st) else None
  | None => None
  end.
Definition try_reent (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      if N.eqb n 2 then
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        if memOK P Dg && tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: (S1, a) :: (S0, H0) :: (S1, b) :: (S0, H1) :: Rt) =>
          if (N.eqb a 6 && N.eqb b 6)%bool then
          match reentChk P G H0 H1 with
          | Some (e, st) =>
            Some (lm_out (stkR [Z.to_N (mReN P Dg e H0)] L0) 2
                    (enc (lin3e1b_fastphi2.phiONW2 (S P) (2 * lin3e0_fastphi.LpF (S P) - 2))) t1
                    (pushn S0 (Z.to_N (UoN (S P) + st)) Rt), 0%N)
          | None => None
          end
          else None
        | _ => None
        end
        else None
      | None => None
      end
      else None
    | None => None
    end
  | _ => None
  end.
Lemma phiONW2_fresh Q : (1 <= Q)%nat ->
  lin3e1b_fastphi2.phiONW2 Q (2 * lin3e0_fastphi.LpF Q - 2) = phiO Q (2 * Lp Q - 2).
Proof.
  intro HQ. pose proof (Lp_ge5 Q HQ) as HL.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (2 * N.of_nat (Lp Q) - 2)%N with (N.of_nat (2 * Lp Q - 2)) by lia.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO Q t1) (N.of_nat (2 * Lp Q - 2))) as E.
  rewrite phiFN_eq in E. unfold phiF, lin3e1b_fastphi2.phiFNW2 in E. injection E as E. exact E.
Qed.
Theorem try_reent_sound c c' k : try_reent c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_reent]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (N.eqb_spec n 2) as [En|]; [|discriminate]. subst n.
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR)
    as [[|[[] G] [|[[] a] [|[[] H0] [|[[] b] [|[[] H1] Rt]]]]]|] eqn:E4; try discriminate.
  destruct (N.eqb_spec a 6) as [Ea|]; [|discriminate]. destruct (N.eqb_spec b 6) as [Eb|]; [|discriminate].
  subst a b. cbn [andb].
  set (P := memP Dg) in *. clearbody P.
  destruct (reentChk P G H0 H1) as [[e st]|] eqn:EC; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  unfold reentChk in EC.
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
  pose proof (reent_step_x P e (N.to_nat H0) (N.to_nat H1) (den L0 0inf) (den Rt 0inf) HP
                ltac:(unfold e; lia) HC HT) as R.
  fold e1 in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR 2 L0 (enc Dg) t1 _ E1 E4)).
  rewrite lm_out_den, pushn_den, lin3s2_train.stkR_cons. cbn [stkR den].
  rewrite phiONW2_fresh by lia.
  rewrite EDg, mReN_eq by exact HP. rewrite <- EDg.
  change (fresh P) with (2 * Lp P - 2)%nat in R. change (fresh (S P)) with (2 * Lp (S P) - 2)%nat in R.
  rewrite <- EDg in R. cbn [trainR] in R. change [S1;S1;S1;S1;S1;S1] with ([S1]^^(N.to_nat 6)) in R.
  replace (N.to_nat G) with (Z.to_nat (Uout P + e)) by (unfold e; lia).
  replace (N.to_nat (Z.to_N (Uout (S P) + stepm (S P) e1 (N.to_nat H1))))
    with (Z.to_nat (Uout (S P) + stepm (S P) e1 (N.to_nat H1))) by lia.
  replace (N.to_nat (Z.to_N (mReZ P e (N.to_nat H0)))) with (mRe P e (N.to_nat H0)) by (unfold mRe; lia).
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
