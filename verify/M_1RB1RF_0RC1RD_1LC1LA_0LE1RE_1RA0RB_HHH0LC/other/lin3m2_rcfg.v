From BusyCoq Require BB62 Helper.
From L3 Require lin3d40_bridge lin3d40_hp lin3m1_nfbal lin3m1_shed lin3m2_aend.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d25_comp lin3d25_train lin3d25_window lin3d28_dd lin3d32_rho lin3d32_climb lin3d32_dd lin3d44_partial lin3d27_death lin3d26_walk lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s2_train.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition c1F (P : nat) : Z := (2 * Z.of_nat P + Z.of_nat (dsum (dg (blkFast P (LpN P - 1)))) + 4)%Z.
Lemma c1F_eq P : (1 <= P)%nat -> c1F P = c1 P.
Proof.
  intro HP. rewrite c1_formula by exact HP. unfold c1F. f_equal. f_equal. f_equal.
  unfold SW. rewrite blkFast_eq. pose proof (Lp_pos P) as Hl.
  replace (LpN P - 1)%N with (N.of_nat (Lp P - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Fixpoint nmk (R : list run) : nat :=
  match R with
  | (S1, k) :: (S0, _) :: R' => if N.eqb k 6 then S (nmk R') else 0
  | _ => 0
  end.
Definition ddRuns : list run := [(S1, 12%N); (S0, 1%N); (S1, 2%N)].
Definition nBN (Dg XB : list nat) (G : N) (q u : nat) : N :=
  (2 + N.of_nat (rl (enc Dg)) + N.of_nat (tlen t1) + G + lin3m1_nfbal.sum6N (lin3d40_bridge.hcN q) + 15 + 4
   + N.of_nat u - (N.of_nat (rl (enc XB)) + N.of_nat (tlen tE)))%N.
Definition try_aend (c : rcfg) : option (rcfg * N) :=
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
          let q := (nmk Rt - 1)%nat in
          match strip (lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ ddRuns) Rt with
          | Some ((S0, Gd) :: Rr) =>
            match aendChk P ((Z.of_N G - UoN P) + c1F P)%Z q 2 with
            | Some (wb, rb, u) =>
              if (N.of_nat (4 + u) <=? Gd)%N then
                let XB := (2 :: dg wb ++ [0])%nat in
                Some (lm_out L0 (nBN Dg XB G q u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
              else None
            | None => None
            end
          | _ => None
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
Lemma den_hcq q Gd Rr :
  den ((lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ ddRuns) ++ (S0, Gd) :: Rr) 0inf =
  trainR (hc q) (Dd *> [S0]^^(N.to_nat Gd) *> den Rr 0inf).
Proof.
  rewrite <- app_assoc, lin3d40_bridge.den_mruns, <- lin3d40_bridge.hc_N. reflexivity.
Qed.
Theorem try_aend_sound c c' k : try_aend c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_aend]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (N.eqb_spec n 2) as [En|]; [|discriminate]. subst n.
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [[|[[] G] Rt]|] eqn:E4; try discriminate.
  set (q := (nmk Rt - 1)%nat).
  destruct (strip (lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ ddRuns) Rt) as [[|[[] Gd] Rr]|] eqn:E5;
    try discriminate.
  set (P := memP Dg) in *.
  destruct (aendChk P ((Z.of_N G - UoN P) + c1F P)%Z q 2) as [[[wb rb] u]|] eqn:EA; [|discriminate].
  destruct (N.leb_spec (N.of_nat (4 + u)) Gd) as [HGd|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in E5.
  rewrite c1F_eq in EA by exact HP. rewrite UoN_eq in EA.
  set (e := (Z.of_N G - Uout P)%Z) in EA.
  assert (HU : (0 <= Uout P + e)%Z) by (unfold e; lia).
  pose proof (lin3m2_aend.aend_x P e q wb rb u (den L0 0inf) [] (N.to_nat Gd - (4 + u)) (den Rr 0inf) HP HU EA) as R.
  cbn [ls] in R.
  pose proof (lm_in LL RR 2 L0 (enc Dg) t1 _ E1 E4) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). rewrite lm_out_den, pushn_den. cbn [den]. rewrite E5, den_hcq.
  change (fresh P) with (2 * Lp P - 2)%nat in R. rewrite <- EDg in R.
  replace (Z.to_nat (Uout P + e)) with (N.to_nat G) in R by (unfold e; lia).
  replace (N.to_nat Gd) with (4 + u + (N.to_nat Gd - (4 + u)))%nat by lia.
  replace (N.to_nat (Gd - N.of_nat (4 + u))) with (N.to_nat Gd - (4 + u))%nat by lia.
  replace (N.to_nat (nBN Dg ((2 :: dg wb ++ [0])%nat) G q u))
    with (lin3m2_aend.nBx P e q (enc ((2 :: dg wb ++ [0])%nat)) u).
  - apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
    exists t. split; [lia|]. exact Ht.
  - unfold lin3m2_aend.nBx, nBN. change (fresh P) with (2 * Lp P - 2)%nat. rewrite <- EDg.
    rewrite lin3d40_bridge.hc_N, lin3m1_nfbal.len_trainL.
    replace (Z.to_nat (Uout P + e)) with (N.to_nat G) by (unfold e; lia). lia.
Qed.
Definition SWF (p : nat) : nat := dsum (dg (blkFast p (LpN p - 1))).
Lemma SWF_eq p : SWF p = SW p.
Proof.
  unfold SWF, SW. rewrite blkFast_eq. pose proof (Lp_pos p) as Hl.
  replace (LpN p - 1)%N with (N.of_nat (Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Definition KturnF (p : nat) : Z := (Z.shiftl 1 (Z.of_nat (2 * p + 3)) - (2 + Z.of_nat (SWF (S p)) - Z.of_nat (SWF p)))%Z.
Lemma KturnF_eq p : KturnF p = Kturn p.
Proof. unfold KturnF, Kturn, delta. rewrite !SWF_eq, Z.shiftl_1_l. reflexivity. Qed.
Fixpoint KdF (q : nat) : Z :=
  match q with O => 0%Z | S O => 8%Z | S (S p as q') => (KturnF q' + KdF q')%Z end.
Lemma KdF_eq q : KdF q = Kd q.
Proof.
  induction q as [|q IH]; [reflexivity|]. destruct q as [|p]; [reflexivity|].
  change (KdF (S (S p))) with (KturnF (S p) + KdF (S p))%Z.
  change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z. rewrite KturnF_eq, IH. reflexivity.
Qed.
Fixpoint MdeathN (q : nat) (n : N) : list N :=
  match q with
  | O => []
  | S O => [(3 + (3 * (2 * LpN 1 - 2) + n))%N]
  | S (S p as q') => (3 + (3 * (2 * LpN q - 2) + n))%N :: MdeathN q' 2
  end.
Lemma MdeathN_eq q : forall n, map N.to_nat (MdeathN q n) = Mdeath q (N.to_nat n).
Proof.
  induction q as [|q IH]; intro n; [reflexivity|]. destruct q as [|p].
  - cbn [MdeathN Mdeath map]. f_equal. pose proof (LpN_eq 1). pose proof (Lp_pos 1). lia.
  - change (MdeathN (S (S p)) n) with ((3 + (3 * (2 * LpN (S (S p)) - 2) + n))%N :: MdeathN (S p) 2).
    change (Mdeath (S (S p)) (N.to_nat n)) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + N.to_nat n))%nat :: Mdeath (S p) 2).
    rewrite map_cons, IH. f_equal. pose proof (LpN_eq (S (S p))). pose proof (Lp_pos (S (S p))). lia.
Qed.
Definition deathRuns (y KdP : Z) (n : N) (P : nat) (Rt : list run) : list run :=
  let wl := MdeathN P n in
  (S0, hd 0%N wl + 3)%N :: lin3d40_bridge.mruns (map N.succ (tl wl)) ++
  (S1, 6%N) :: (S0, 6%N) :: (S1, 12%N) :: (S0, 1%N) :: (S1, 2%N) :: pushn S0 (Z.to_N (y - KdP)) Rt.
Definition try_death (c : rcfg) : option (rcfg * N) :=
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
          let KdP := KdF P in
          if Z.leb KdP y then Some ((C, L0, S1, deathRuns y KdP n P Rt), 0%N) else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma map_succ_N L : map N.to_nat (map N.succ L) = map S (map N.to_nat L).
Proof. induction L as [|x L IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. lia. Qed.
Theorem try_death_sound c c' k : try_death c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_death]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [[|[[] G] Rt]|] eqn:E4; try discriminate.
  set (P := memP Dg) in *.
  destruct (Z.leb_spec (KdF P) (Z.of_N G - UoN P)) as [Hy|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite KdF_eq, UoN_eq in *.
  set (y := (Z.of_N G - Uout P)%Z) in *.
  pose proof (lin3m1_shed.train_free_x P y (N.to_nat G) (den L0 0inf) [] [] (N.to_nat n) (den Rt 0inf) HP
                (Forall_nil _) ltac:(unfold y; lia) Hy) as R.
  cbn [app] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) t1 _ E1 E4)).
  change (fresh P) with (2 * Lp P - 2)%nat in R. rewrite <- EDg in R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. rewrite denote_eq. cbn [den] in Ht |- *.
  replace (den (deathRuns y (Kd P) n P Rt) 0inf) with
    ([S0] *> rs (fw [] (repeat Tp (S (hd 0%nat (lin3m1_shed.wlist [] P (N.to_nat n))))))
       ([S0] *> trainR (map S (tl (lin3m1_shed.wlist [] P (N.to_nat n))))
          (mk6 *> rs (tl0 (repeat Tp 7)) (lin3d27_death.Ddeath *> [S0]^^(Z.to_nat (y - Kd P)) *> den Rt 0inf)))).
  { exact Ht. }
  unfold deathRuns, lin3m1_shed.wlist. cbn [app fw].
  destruct (lin3m1_shed.Mdeath_cons P (N.to_nat n) HP) as (m & Ms & EM).
  pose proof (MdeathN_eq P n) as EN. rewrite EM in EN.
  destruct (MdeathN P n) as [|mN MsN] eqn:EMN; [discriminate|]. cbn [map] in EN. injection EN as Em EMs.
  rewrite EM. cbn [hd tl].
  replace (fw [] (repeat Tp (S m))) with (repeat Tp (S m)) by reflexivity.
  rewrite lin3d40_hp.rs_rep. change (tl0 (repeat Tp 7)) with (repeat Tp 6). rewrite lin3d40_hp.rs_rep.
  rewrite lin3d40_bridge.den_cons1, lin3d40_bridge.den_mruns, map_succ_N, EMs. cbn [den]. rewrite pushn_den.
  rewrite <- Em. rewrite lin3d40_hp.zeros_r.
  replace (N.to_nat (Z.to_N (y - Kd P))) with (Z.to_nat (y - Kd P)) by lia.
  replace (N.to_nat (mN + 3)) with (S (S (S (N.to_nat mN)))) by lia.
  reflexivity.
Qed.
