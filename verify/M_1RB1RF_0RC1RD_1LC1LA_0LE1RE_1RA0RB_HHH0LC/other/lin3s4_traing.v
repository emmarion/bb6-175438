From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d39_inst lin3e0_fastphi lin3e1b_fastphi2 lin3m1_shed lin3m3_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_lock lin3d25_comp lin3d25_train lin3d25_window lin3d44_partial lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s2_train.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Lemma usedW_eq F s k : lin3m3_child.usedW F s k = usedFN F s k.
Proof. unfold lin3m3_child.usedW, usedFN, cellsFN, cellsP. rewrite !lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Definition FO1 (P : nat) : fam := FO P t1.
Definition g1chk (P : nat) (e : Z) (H : N) : option (Z * N) :=
  let s0 := (2 * lin3e0_fastphi.LpF P - 2)%N in
  let U := UoN P in
  if (Nat.leb 2 P && Z.leb e (- TN P) && Z.eqb (Z.modulo e 4) 1 && Z.leb 1 (U + e))%bool then
    let G := Z.to_N (U + e) in
    let k0 := lin3m3_child.jumpKW (FO1 P) s0 (G - 1) in
    if (N.leb (k0 + 1) s0 && N.eqb (lin3m3_child.usedW (FO1 P) s0 k0) (G - 1) &&
        N.eqb (lin3m3_child.usedW (FO1 P) s0 (k0 + 1)) (G + 3))%bool then
      let s := (s0 - k0)%N in
      if (N.leb 2 s && N.leb (s - 1) (lin3e0_fastphi.LpF P) &&
          lin3m1_shed.c1w (lin3e1b_fastphi2.blkW2 P (s - 2)))%bool then
        let e' := (4 * e + (Z.of_N H - pw2 P) + lin3d39_inst.cAN P - 24)%Z in
        if Z.leb 0 (U + e') then Some (e', Z.to_N (pw2 P - lin3d39_inst.cAN P - 3 * e - 1 + 24))
        else None
      else None
    else None
  else None.
Lemma blk_fast2 P n : lin3e1b_fastphi2.blkW2 P (N.of_nat n) = blk P n.
Proof. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq, blkN_eq. reflexivity. Qed.
Theorem g1chk_sound P e H e' m l0 r : g1chk P e H = Some (e', m) ->
  (0 <= Uout P + e')%Z /\
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> mk6 *> [S0]^^(N.to_nat H) *> r)
    -[tm]->+
  cfgR (ls l0 [2; 3 + N.to_nat m]) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e')) *> r).
Proof.
  unfold g1chk.
  destruct (Nat.leb 2 P && Z.leb e (- TN P) && Z.eqb (Z.modulo e 4) 1 && Z.leb 1 (UoN P + e))%bool eqn:E1;
    [|discriminate].
  apply andb_prop in E1 as [E1 E4]. apply andb_prop in E1 as [E1 E3]. apply andb_prop in E1 as [E1 E2].
  apply Nat.leb_le in E1. apply Z.leb_le in E2. apply Z.eqb_eq in E3. apply Z.leb_le in E4.
  rewrite TN_eq in E2. rewrite UoN_eq in *.
  set (G := Z.to_N (Uout P + e)) in *.
  set (s0 := (2 * lin3e0_fastphi.LpF P - 2)%N) in *.
  set (k0 := lin3m3_child.jumpKW (FO1 P) s0 (G - 1)) in *.
  destruct (N.leb (k0 + 1) s0 && N.eqb (lin3m3_child.usedW (FO1 P) s0 k0) (G - 1) &&
            N.eqb (lin3m3_child.usedW (FO1 P) s0 (k0 + 1)) (G + 3))%bool eqn:E5; [|discriminate].
  apply andb_prop in E5 as [E5 E7]. apply andb_prop in E5 as [E5 E6].
  apply N.leb_le in E5. apply N.eqb_eq in E6. apply N.eqb_eq in E7.
  destruct (N.leb 2 (s0 - k0) && N.leb (s0 - k0 - 1) (lin3e0_fastphi.LpF P) &&
            lin3m1_shed.c1w (lin3e1b_fastphi2.blkW2 P (s0 - k0 - 2)))%bool eqn:E8; [|discriminate].
  apply andb_prop in E8 as [E8 E9]. apply andb_prop in E8 as [E8' E8]. apply N.leb_le in E8. apply N.leb_le in E8'.
  destruct (Z.leb_spec 0 (Uout P + (4 * e + (Z.of_N H - pw2 P) + lin3d39_inst.cAN P - 24))) as [E10|]; [|discriminate].
  intro HS. apply Some_pair_inj in HS. destruct HS as [<- <-].
  assert (HP : (1 <= P)%nat) by lia. pose proof (Lp_ge5 P HP) as HL.
  rewrite <- (lin3d39_inst.cAN_eq P HP), pw2_eq in *.
  assert (Es0 : s0 = N.of_nat (fresh P)).
  { unfold s0, fresh, fresh. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. lia. }
  set (k := N.to_nat k0).
  assert (Ek0 : k0 = N.of_nat k) by (unfold k; lia).
  rewrite usedW_eq in E6, E7. unfold FO1 in E6, E7.
  rewrite Es0, Ek0, usedFN_eq in E6. rewrite Es0, Ek0 in E7.
  replace (N.of_nat k + 1)%N with (N.of_nat (k + 1)) in E7 by lia. rewrite usedFN_eq in E7.
  assert (Hk : (k + 1 <= fresh P)%nat) by (unfold k, fresh in *; rewrite Es0 in E5; unfold fresh in E5; lia).
  set (s := (fresh P - k)%nat).
  assert (HU1 : UO P t1 s = (1 - e)%Z).
  { pose proof (usedF_UO P (fresh P) k ltac:(lia) ltac:(unfold fresh; lia)) as U. unfold s.
    unfold Uout, fresh in *. unfold G in E6. unfold fresh in E6. lia. }
  assert (HU0 : UO P t1 (s - 1) = (- 3 - e)%Z).
  { pose proof (usedF_UO P (fresh P) (k + 1) ltac:(lia) ltac:(unfold fresh; lia)) as U.
    replace (fresh P - (k + 1))%nat with (s - 1)%nat in U by (unfold s; lia). clearbody s.
    unfold Uout, fresh in *. unfold G in E7. unfold fresh in E7. lia. }
  assert (Es : (s0 - k0 = N.of_nat s)%N) by (unfold s; rewrite Es0, Ek0; unfold fresh; lia).
  rewrite Es in E8, E9. rewrite lin3e0_fastphi.LpF_eq, LpN_eq in E8.
  replace (N.of_nat s - 2)%N with (N.of_nat (s - 1 - 1)) in E9 by lia.
  rewrite blk_fast2 in E9.
  rewrite Es in E8'.
  assert (Hs1 : (1 <= s - 1 <= Lp P)%nat) by lia.
  pose proof (lin3m1_shed.c1w_sound P (s - 1) Hs1 E9) as HC1.
  set (h := Z.to_nat (Uout P + (4 * e + (Z.of_N H - 2 ^ muZ P) + cA P - 24))).
  split; [lia|].
  assert (HG : Z.of_nat (Z.to_nat (Uout P + e)) = (Uout P + e)%Z) by lia.
  assert (HH : Z.of_nat (N.to_nat H) = Hblank P e 1 h).
  { unfold h, Hblank. change (gterm 1) with 24%Z. rewrite N_nat_Z, (Z2Nat.id _ E10). unfold cA. lia. }
  pose proof (lin3m1_shed.comp_g1_x P e s (Z.to_nat (Uout P + e)) (N.to_nat H) h l0 r E1 E2
                ltac:(exact E3) ltac:(unfold s in *; unfold fresh in *; lia) HU1 HU0 HC1 HG HH) as R.
  unfold fresh in R.
  replace (N.to_nat (Z.to_N (2 ^ muZ P - cA P - 3 * e - 1 + 24))) with (Z.to_nat (lin3m1_shed.mE P e + 24))
    by (unfold lin3m1_shed.mE; lia).
  exact R.
Qed.
Fixpoint twalk2 (P : nat) (T U C W : Z) (e : Z) (R : list run) (acc : list N) (ng : nat) {struct R}
  : Z * list N * list run * nat :=
  match R with
  | (S1, k) :: R1 =>
    match R1 with
    | (S0, H) :: R2 =>
      if twOK T U C W k e H then twalk2 P T U C W (stepZ U C W e H) R2 (Z.to_N (W - C - 3 * e - 1) :: acc) ng
      else if N.eqb k 6 then
        match g1chk P e H with
        | Some (e', m) => twalk2 P T U C W e' R2 (m :: acc) (S ng)
        | None => (e, acc, R, ng)
        end
      else (e, acc, R, ng)
    | _ => (e, acc, R, ng)
    end
  | _ => (e, acc, R, ng)
  end.
Lemma twalk2_sound P : (1 <= P)%nat ->
  forall R e acc ng L0 e' acc' R' ng',
  twalk2 P (Tthr P) (Uout P) (cA P) (2 ^ muZ P)%Z e R acc ng = (e', acc', R', ng') -> (0 <= Uout P + e)%Z ->
  (0 <= Uout P + e')%Z /\
  cfgR (den (stkR acc L0) 0inf) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> den R 0inf)
    -[tm]->*
  cfgR (den (stkR acc' L0) 0inf) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e')) *> den R' 0inf).
Proof.
  intro HP. fix IH 1. intros R e acc ng L0 e' acc' R' ng' Hw HU.
  destruct R as [|[[] k] R1].
  - cbn in Hw. injection Hw as <- <- <- <-. split; [exact HU|apply evstep_refl].
  - cbn in Hw. injection Hw as <- <- <- <-. split; [exact HU|apply evstep_refl].
  - destruct R1 as [|[[] H] R2].
    + cbn in Hw. injection Hw as <- <- <- <-. split; [exact HU|apply evstep_refl].
    + cbn [twalk2] in Hw. destruct (twOK _ _ _ _ k e H) eqn:Ek.
      * unfold twOK in Ek. repeat (apply andb_prop in Ek as [Ek ?]).
        apply N.eqb_eq in Ek. subst k.
        match goal with H1 : Z.leb e _ = true, H2 : Z.even e = true, H3 : Z.leb 0 _ = true |- _ =>
          apply Z.leb_le in H1; apply Z.leb_le in H3; rename H1 into Hc; rename H2 into Hev; rename H3 into Hn end.
        assert (Est : stepZ (Uout P) (cA P) (2 ^ muZ P) e H = stepm P e (N.to_nat H)).
        { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
        rewrite Est in Hw, Hn.
        destruct (IH R2 _ _ _ L0 e' acc' R' ng' Hw ltac:(lia)) as [HU' Hrun].
        split; [exact HU'|].
        eapply evstep_trans; [|exact Hrun].
        apply progress_evstep.
        rewrite stkR_cons.
        assert (Em : N.to_nat (Z.to_N (2 ^ muZ P - cA P - 3 * e - 1)) = mmem P e) by (unfold mmem; lia).
        rewrite Em.
        cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
        exact (comp1 P _ e (N.to_nat H) (den R2 0inf) HP Hc Hev HU ltac:(lia)).
      * destruct (N.eqb_spec k 6) as [->|]; [|injection Hw as <- <- <- <-; split; [exact HU|apply evstep_refl]].
        destruct (g1chk P e H) as [[e1 m]|] eqn:Eg; [|injection Hw as <- <- <- <-; split; [exact HU|apply evstep_refl]].
        destruct (g1chk_sound P e H e1 m (den (stkR acc L0) 0inf) (den R2 0inf) Eg) as [HU1 Hr1].
        destruct (IH R2 _ _ _ L0 e' acc' R' ng' Hw HU1) as [HU' Hrun].
        split; [exact HU'|].
        eapply evstep_trans; [|exact Hrun].
        apply progress_evstep.
        rewrite stkR_cons. cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6. exact Hr1.
    + cbn in Hw. injection Hw as <- <- <- <-. split; [exact HU|apply evstep_refl].
Qed.
Definition try_traing (c : rcfg) : option (rcfg * N) :=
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
        | Some ((S0, G) :: Rt) =>
          let '(T', U, Cc, W) := konst P in
          let '(e', acc, R', ng) := twalk2 P T' U Cc W (Z.of_N G - U) Rt [] 0 in
          match ng with
          | O => None
          | _ => Some (lm_out (stkR acc L0) 2 (enc Dg) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
          end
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
Theorem try_traing_sound c c' k : try_traing c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_traing]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (N.eqb_spec n 2) as [En|]; [|discriminate]. subst n.
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [[|[[] G] Rt]|] eqn:E4; try discriminate.
  unfold konst.
  destruct (twalk2 (memP Dg) (TN (memP Dg)) (UoN (memP Dg)) (lin3d39_inst.cAN (memP Dg)) (pw2 (memP Dg))
              (Z.of_N G - UoN (memP Dg)) Rt [] 0) as [[[e' acc] R'] ng] eqn:Ew.
  destruct ng as [|ng]; [discriminate|].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  set (P := memP Dg) in *.
  rewrite TN_eq, UoN_eq, <- (lin3d39_inst.cAN_eq P HP), pw2_eq in Ew.
  destruct (twalk2_sound P HP Rt _ [] 0 L0 e' acc R' (S ng) Ew ltac:(lia)) as [HU Hrun].
  pose proof (lm_in LL RR 2 L0 (enc Dg) t1 _ E1 E4) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE).
  rewrite lm_out_den, pushn_den.
  cbn [den] in Hrun |- *. rewrite <- EDg in Hrun.
  replace (N.to_nat G) with (Z.to_nat (Uout P + (Z.of_N G - Uout P))) by lia.
  rewrite UoN_eq.
  replace (N.to_nat (Z.to_N (Uout P + e'))) with (Z.to_nat (Uout P + e')) by lia.
  apply multistep_evstep_iff in Hrun. destruct Hrun as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
