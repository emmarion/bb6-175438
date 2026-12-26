From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3m2_ahalf lin3m2_rcfg lin3m3_ovf lin3s6_death.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d25_window lin3d27_death lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s2_train lin3m3_child lin3s8_bor lin3s4_sim.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition SWQ (p : nat) : nat := dsum (dg (lin3e1b_fastphi2.blkW2 p (lin3e0_fastphi.LpF p - 1))).
Lemma SWQ_eq p : SWQ p = lin3m2_rcfg.SWF p.
Proof.
  unfold SWQ, lin3m2_rcfg.SWF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, lin3e0_fastphi.LpF_eq.
  reflexivity.
Qed.
Definition geoK (q : nat) : Z := ((Z.shiftl 1 (Z.of_nat (2 * q + 3)) - 32) / 3)%Z.
Lemma geoK_S q : (1 <= q)%nat -> geoK (S q) = (geoK q + Z.shiftl 1 (Z.of_nat (2 * q + 3)))%Z.
Proof.
  intro Hq. unfold geoK. rewrite !Z.shiftl_1_l.
  replace (Z.of_nat (2 * S q + 3)) with (Z.of_nat (2 * q + 3) + 2)%Z by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 2)%Z with 4%Z.
  replace (2 ^ Z.of_nat (2 * q + 3) * 4 - 32)%Z with ((2 ^ Z.of_nat (2 * q + 3) - 32) + 2 ^ Z.of_nat (2 * q + 3) * 3)%Z
    by ring.
  rewrite Z.div_add by lia. reflexivity.
Qed.
Definition KdC (q : nat) : Z :=
  match q with
  | O => 0%Z
  | S _ => (8 + geoK q - 2 * (Z.of_nat q - 1) - Z.of_nat (SWQ q) + Z.of_nat (SWQ 1))%Z
  end.
Lemma KdC_eq q : KdC q = lin3m2_rcfg.KdF q.
Proof.
  induction q as [|q IH]; [reflexivity|].
  destruct q as [|p].
  - unfold KdC. unfold geoK. cbn. reflexivity.
  - change (lin3m2_rcfg.KdF (S (S p))) with (lin3m2_rcfg.KturnF (S p) + lin3m2_rcfg.KdF (S p))%Z.
    rewrite <- IH. unfold KdC, lin3m2_rcfg.KturnF. rewrite geoK_S by lia. rewrite !SWQ_eq.
    replace (2 * S p + 3)%nat with (2 * S p + 3)%nat by reflexivity. lia.
Qed.
Local Close Scope N_scope.
Definition try_child9F (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              Nat.leb 3 Pb)%bool then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some ((S0, gbc) :: R1) =>
            match strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1 with
            | Some ((S0, Gr) :: Rt) =>
              match childRun8 fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (UoN (Pb - 1) + KdC (Pb - 1) + Z.of_nat uf)%Z in
                if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
                  Some (lm_out L0 (inc + n) (enc (phiON P' s')) t1
                          (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
                else None
              | None => None
              end
            | _ => None
            end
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
Theorem try_child9F_sound fs fu fc c c' k : try_child9F fs fu fc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_child9F]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try discriminate.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            Nat.leb 3 Pb)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb HPb]. apply andb_prop in Eb as [Eb ED]. apply andb_prop in Eb as [ET _].
  apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED. apply Nat.leb_le in HPb.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc tE)) RR) as [[|[[] gbc] R1]|] eqn:E4; try discriminate.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|] eqn:E5; try discriminate.
  destruct (childRun8 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|] eqn:EC; [|discriminate].
  rewrite KdC_eq.
  destruct (Z.leb 0 (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf) &&
            Z.leb (Z.of_nat cE + (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)) (Z.of_N Gr))%bool eqn:EU;
    [|discriminate].
  apply andb_prop in EU as [HU0 HU]. apply Z.leb_le in HU0. apply Z.leb_le in HU.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (childRun8_spec _ _ _ _ _ _ _ EC) as [ct Hc].
  destruct (ex_intro (fun P => Pb = S P) (Pb - 1)%nat ltac:(lia)) as [P EP]. subst Pb.
  replace (S P - 1)%nat with P in * by lia.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HU, HU0.
  apply strip_spec in E5. subst R1.
  set (G2 := (N.to_nat Gr - cE)%nat).
  set (g := Z.to_nat (Z.of_N Gr - Z.of_nat cE - (Uout P + Kd P + Z.of_nat uf))).
  pose proof (childChk_run P rho gbc ct P' s' uf inc cE (den L0 0inf) [] (N.to_nat n) G2 g (den Rt 0inf) Hc
                ltac:(unfold G2; lia) ltac:(unfold g, G2; lia)) as R.
  cbn [ls] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) tE _ E1 E4)).
  rewrite lm_out_den, pushn_den.
  assert (EDg : Dg = phiEN (S P) rho).
  { rewrite ED. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE (S P) tE) rho) as E.
    cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. unfold lin3e1b_fastphi2.phiENW2, phiEN. rewrite E. reflexivity. }
  rewrite <- EDg in R.
  cbn [den]. rewrite den_app, rle_cells_den, lin3m3_ovf.WOvN_eq. cbn [den].
  replace (N.to_nat Gr) with (cE + G2)%nat by (unfold G2; lia).
  replace (N.to_nat (Z.to_N (Z.of_N Gr - Z.of_nat cE - (UoN P + lin3m2_rcfg.KdF P + Z.of_nat uf)))) with g
    by (unfold g; rewrite UoN_eq, lin3m2_rcfg.KdF_eq; lia).
  assert (EW : forall X, lin3m2_ahalf.WOv (S P) *> X = D7 (Vpl (S P)) (tc tE *> X)).
  { intro X. unfold D7, lin3m2_ahalf.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. }
  rewrite EW.
  replace (N.to_nat (inc + n)) with (N.to_nat inc + N.to_nat n)%nat by lia.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Definition try_deathK (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        if memOK P Dg && tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) =>
          let y := (Z.of_N G - UoN P)%Z in
          let KdP := KdC P in
          if Z.leb KdP y then Some ((C, L0, S1, lin3m2_rcfg.deathRuns y KdP n P Rt), 0%N) else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_deathK_eq c : try_deathK c = lin3m2_rcfg.try_death c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_deathK lin3m2_rcfg.try_death].
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  rewrite KdC_eq. reflexivity.
Qed.
Definition try_death3 (c : rcfg) : option (rcfg * N) :=
  if lin3s6_death.death_quick c then None else try_deathK c.
Theorem try_death3_sound : MSound try_death3.
Proof.
  intros c c' k. unfold try_death3. destruct (lin3s6_death.death_quick c); [discriminate|].
  rewrite try_deathK_eq. apply lin3m2_rcfg.try_death_sound.
Qed.
