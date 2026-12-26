From BusyCoq Require BB62 Helper.
From L3 Require lin3d40_bridge lin3d40_hp lin3e0_fastphi lin3e1b_fastphi2 lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition WOvN (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkFast Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvN_eq Pb : WOvN Pb = WOv Pb.
Proof.
  unfold WOvN, WOv. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. pose proof (Lp_pos Pb).
  replace (LpN Pb - 1)%N with (N.of_nat (Lp Pb - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Lemma phiENW2_eq Pb rho : lin3e1b_fastphi2.phiENW2 Pb (N.of_nat rho) = phiE Pb rho.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE Pb tE) (N.of_nat rho)) as E.
  rewrite phiFN_eq in E. cbn [lin3e1b_fastphi2.phiFNW2 phiF] in E. injection E as E. unfold lin3e1b_fastphi2.phiENW2, phiE. rewrite E. reflexivity.
Qed.
Definition cOvN (Pb : nat) : nat :=
  match roundT (enc (lin3e1b_fastphi2.phiENW2 Pb 0)) tE with Some (_, _, c) => c | None => 0%nat end.
Lemma cOvN_eq Pb : cOvN Pb = cOv Pb.
Proof. unfold cOvN, cOv. change 0%N with (N.of_nat 0). rewrite phiENW2_eq. reflexivity. Qed.
Definition usedOv (Pb : nat) (rho : N) : N := (usedFN (FE Pb tE) rho rho + N.of_nat (cOvN Pb))%N.
Definition blankfix (o : option (list run)) (u : N) : option (list run) :=
  match o with Some [] => Some [(S0, u)] | _ => o end.
Lemma blankfix_den R0 u R1 : blankfix (Some R0) u = Some R1 -> den R0 0inf = den R1 0inf.
Proof.
  destruct R0 as [|x R0]; cbn [blankfix]; intro H; injection H as <-; [|reflexivity].
  cbn [den]. symmetry. apply zeros_inf.
Qed.
Definition try_bcovf (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              N.ltb rho (lin3e0_fastphi.LpF Pb))%bool then
          match blankfix (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) (usedOv Pb rho) with
          | Some ((S0, G0) :: Rt) =>
            let u := usedOv Pb rho in
            if (u <=? G0)%N then
              Some ((C, L0, S1, (S0, 5 + 3 * rho + n)%N :: rle_cells (WOvN Pb) ++ pushn S0 (G0 - u) Rt), 0%N)
            else None
          | _ => None
          end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_bcovf_sound c c' k : try_bcovf c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_bcovf]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try discriminate.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            N.ltb rho (lin3e0_fastphi.LpF Pb))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hr]. apply andb_prop in Eb as [Eb ED]. apply andb_prop in Eb as [ET _].
  apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED. apply N.ltb_lt in Hr.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq in Hr.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc tE)) RR) as [R0|] eqn:E4; [|discriminate].
  destruct (blankfix (Some R0) (usedOv Pb rho)) as [[|[[] G0] Rt]|] eqn:E4b; try discriminate.
  pose proof (blankfix_den R0 (usedOv Pb rho) _ E4b) as ER0. cbn [den] in ER0.
  destruct (N.leb_spec (usedOv Pb rho) G0) as [Hu|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  set (r := N.to_nat rho).
  assert (EDg : Dg = phiE Pb r) by (unfold r; rewrite ED, <- phiENW2_eq, N2Nat.id; reflexivity).
  assert (Hrn : r < Lp Pb) by (unfold r; lia).
  assert (EU : N.to_nat (usedOv Pb rho) = usedF (FE Pb tE) r r + cOv Pb).
  { unfold usedOv. rewrite N2Nat.inj_add, Nat2N.id, cOvN_eq.
    replace rho with (N.of_nat r) by (unfold r; lia). rewrite usedFN_eq, Nat2N.id. reflexivity. }
  pose proof (bc_ovf_x Pb r (den L0 0inf) [] (N.to_nat n) (N.to_nat (G0 - usedOv Pb rho)) (den Rt 0inf) Hrn) as R.
  cbn [ls] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) tE _ E1 E4)).
  rewrite ER0. rewrite EDg.
  replace (N.to_nat G0) with (usedF (FE Pb tE) r r + cOv Pb + N.to_nat (G0 - usedOv Pb rho)) by lia.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. rewrite denote_eq.
  unfold lin3w_wipe.CHr in Ht. cbn [ls] in Ht.
  replace (den ((S0, (5 + 3 * rho + n)%N) :: rle_cells (WOvN Pb) ++ pushn S0 (G0 - usedOv Pb rho) Rt) 0inf)
    with (S0 >> rs (repeat Tp (S (3 + (3 * r + N.to_nat n)))) (WOv Pb *> [S0]^^(N.to_nat (G0 - usedOv Pb rho)) *> den Rt 0inf)).
  { exact Ht. }
  rewrite lin3d40_bridge.den_cons1, den_app, rle_cells_den, pushn_den, lin3d40_hp.rs_rep, WOvN_eq.
  replace (N.to_nat (5 + 3 * rho + n)) with (S (S (3 + (3 * r + N.to_nat n)))) by (unfold r; lia).
  rewrite lpow_S_cons. reflexivity.
Qed.
