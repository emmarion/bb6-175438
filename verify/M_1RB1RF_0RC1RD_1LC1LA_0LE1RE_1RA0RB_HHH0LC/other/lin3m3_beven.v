From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d39_inst lin3d40_bridge lin3d40_hp lin3e0_fastphi lin3m1_shed lin3m2_rcfg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d27_death lin3d42_bend lin3d44_partial lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s2_train.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Theorem beven_end p l0 n G H' R : (1 <= p)%nat ->
  (0 <= Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z ->
  TrainOK (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) [H'] ->
  (Kd (S p) <= stepm (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) H')%Z ->
  cfgR l0 n (enc (phiO (S (S p)) (2 * Lp (S (S p)) - 2))) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H' *> R) -[tm]->+
  l0 {{C}}> [S1;S0] *> rs (repeat Tp (S (mshedB (S (S p)) n)))
    ([S0] *> trainR (map S (mmem (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) :: Mdeath (S p) 2))
       (mk6 *> rs (tl0 (repeat Tp 7))
          (Ddeath *> [S0]^^(Z.to_nat (stepm (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) H' - Kd (S p))) *> R))).
Proof.
  intros Hp Hroom HT HKd.
  set (e' := (Z.of_nat G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  destruct (life_shed p l0 n G (mk6 *> [S0]^^H' *> R) Hp Hroom) as (G2 & HG2 & R3).
  assert (EG2 : G2 = Z.to_nat (Uout (S p) + e')) by (unfold e'; lia). subst G2.
  destruct HT as (Hc & Hev & Hh & _).
  pose proof (lin3s2_train.comp1 (S p) (ls l0 (dstk [mshedB (S (S p)) n])) e' H' R ltac:(lia) Hc Hev
                ltac:(unfold e' in *; lia) Hh) as R4.
  change [2; 3 + mmem (S p) e'] with (dstk [mmem (S p) e']) in R4.
  rewrite <- ls_app', <- dstk_app42 in R4. cbn [app] in R4.
  set (h' := Z.to_nat (Uout (S p) + stepm (S p) e' H')) in R4.
  pose proof (lin3m1_shed.death_walk (S p) l0 [] [] [mshedB (S (S p)) n; mmem (S p) e'] 2 h' R ltac:(lia)
                (Forall_nil _) ltac:(unfold h'; lia)) as R5.
  cbn [app ls] in R5. unfold fresh in R5.
  replace (Z.to_nat (Z.of_nat h' - Uout (S p) - Kd (S p))) with (Z.to_nat (stepm (S p) e' H' - Kd (S p))) in R5
    by (unfold h'; f_equal; lia).
  unfold lin3m1_shed.wlist in R5. cbn [app hd tl] in R5.
  eapply progress_trans; [exact R3|]. eapply progress_trans; [exact R4|]. exact R5.
Qed.
Definition deathRunsL (m : N) (Ms : list N) (g : N) (Rt : list run) : list run :=
  (S0, m + 3)%N :: lin3d40_bridge.mruns (map N.succ Ms) ++
  (S1, 6%N) :: (S0, 6%N) :: (S1, 12%N) :: (S0, 1%N) :: (S1, 2%N) :: pushn S0 g Rt.
Lemma den_deathRunsL m Ms g Rt :
  den (deathRunsL m Ms g Rt) 0inf =
  [S0] *> rs (repeat Tp (S (N.to_nat m)))
    ([S0] *> trainR (map S (map N.to_nat Ms))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(N.to_nat g) *> den Rt 0inf))).
Proof.
  unfold deathRunsL.
  rewrite lin3d40_hp.rs_rep. change (tl0 (repeat Tp 7)) with (repeat Tp 6). rewrite lin3d40_hp.rs_rep.
  rewrite lin3d40_bridge.den_cons1, lin3d40_bridge.den_mruns, lin3m2_rcfg.map_succ_N. cbn [den]. rewrite pushn_den.
  rewrite lin3d40_hp.zeros_r.
  replace (N.to_nat (m + 3)) with (S (S (S (N.to_nat m)))) by lia.
  reflexivity.
Qed.
Definition mshedBN (P : nat) (n : N) : N := (3 + (3 * (2 * lin3e0_fastphi.LpF P - 2) + n))%N.
Lemma mshedBN_eq P n : N.to_nat (mshedBN P n) = mshedB P (N.to_nat n).
Proof.
  unfold mshedBN, mshedB. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. pose proof (Lp_pos P). lia.
Qed.
Definition mmemZ (P : nat) (e : Z) : Z := (pw2 P - lin3d39_inst.cAN P - 3 * e - 1)%Z.
Lemma mmemZ_eq P e : (1 <= P)%nat -> Z.to_nat (mmemZ P e) = mmem P e.
Proof. intro HP. unfold mmemZ, mmem. rewrite pw2_eq, <- (lin3d39_inst.cAN_eq P HP). reflexivity. Qed.
Definition bevenChk (P : nat) (G H' : N) : option (Z * Z) :=
  let p1 := (P - 1)%nat in
  let e' := (Z.of_N G - UoN P - lin3m2_rcfg.KturnF p1)%Z in
  let st := stepZ (UoN p1) (lin3d39_inst.cAN p1) (pw2 p1) e' H' in
  if (Nat.leb 3 P && Z.leb 0 (e' + UoN p1) && Z.leb e' (- TN p1) && Z.even e' && Z.leb 0 (st + UoN p1) &&
      Z.leb (lin3m2_rcfg.KdF p1) st)%bool
  then Some (e', st) else None.
Definition try_beven (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        if memOK P Dg && tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: (S1, m6) :: (S0, H') :: Rt) =>
          if N.eqb m6 6 then
          match bevenChk P G H' with
          | Some (e', st) =>
            Some ((C, L0, S1, deathRunsL (mshedBN P n) (Z.to_N (mmemZ (P - 1) e') :: lin3m2_rcfg.MdeathN (P - 1) 2)
                                 (Z.to_N (st - lin3m2_rcfg.KdF (P - 1))) Rt), 0%N)
          | None => None
          end
          else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_beven_sound c c' k : try_beven c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_beven]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR)
    as [[|[[] G] [|[[] m6] [|[[] H'] Rt]]]|] eqn:E4; try discriminate.
  destruct (N.eqb_spec m6 6) as [Em|]; [|discriminate]. subst m6.
  set (P := memP Dg) in *.
  destruct (bevenChk P G H') as [[e' st]|] eqn:EB; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  unfold bevenChk in EB.
  destruct (Nat.leb 3 P && _ && _ && _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EB as <- <-.
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with
  | H1 : Nat.leb 3 P = true, H2 : Z.leb 0 _ = true, H3 : Z.leb _ (- _) = true, H4 : Z.even _ = true,
    H5 : Z.leb 0 (_ + _) = true, H6 : Z.leb (lin3m2_rcfg.KdF _) _ = true |- _ =>
      apply Nat.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H5;
      apply Z.leb_le in H6; rename H1 into H3P, H2 into Hroom, H3 into Hc, H4 into Hev, H5 into Hh, H6 into HKd
  end.
  clearbody P. destruct (ex_intro (fun p => P = S (S p)) (P - 2)%nat ltac:(lia)) as [p EP]. subst P.
  replace (S (S p) - 1)%nat with (S p) in * by lia.
  rewrite lin3m2_rcfg.KturnF_eq, !UoN_eq, TN_eq, lin3m2_rcfg.KdF_eq, <- (lin3d39_inst.cAN_eq (S p) ltac:(lia)),
    pw2_eq in *.
  set (e := (Z.of_N G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  assert (Est : stepZ (Uout (S p)) (cA (S p)) (2 ^ muZ (S p)) e H' = stepm (S p) e (N.to_nat H')).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in *.
  pose proof (beven_end p (den L0 0inf) (N.to_nat n) (N.to_nat G) (N.to_nat H') (den Rt 0inf) ltac:(lia)
                ltac:(unfold e in Hroom; lia)) as R.
  rewrite N_nat_Z in R. fold e in R.
  specialize (R ltac:(cbn [TrainOK]; repeat split; try assumption; lia) HKd).
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) t1 _ E1 E4)).
  rewrite <- EDg in R. cbn [den] in R. change ([S1]^^(N.to_nat 6)) with mk6 in R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. rewrite denote_eq.
  change (den L0 0inf {{C}}> [S1;S0] *> ?X) with (den L0 0inf {{C}}> S1 >> ([S0] *> X)) in Ht.
  change ((C, (den L0 0inf, S1, den (deathRunsL (mshedBN (S (S p)) n) (Z.to_N (mmemZ (S p) e) :: lin3m2_rcfg.MdeathN (S p) 2)
              (Z.to_N (stepm (S p) e (N.to_nat H') - Kd (S p))) Rt) 0inf)))
    with (den L0 0inf {{C}}> S1 >> den (deathRunsL (mshedBN (S (S p)) n) (Z.to_N (mmemZ (S p) e) :: lin3m2_rcfg.MdeathN (S p) 2)
              (Z.to_N (stepm (S p) e (N.to_nat H') - Kd (S p))) Rt) 0inf).
  assert (ED : den (deathRunsL (mshedBN (S (S p)) n) (Z.to_N (mmemZ (S p) e) :: lin3m2_rcfg.MdeathN (S p) 2)
              (Z.to_N (stepm (S p) e (N.to_nat H') - Kd (S p))) Rt) 0inf =
     [S0] *> rs (repeat Tp (S (mshedB (S (S p)) (N.to_nat n))))
       ([S0] *> trainR (map S (mmem (S p) e :: Mdeath (S p) 2))
          (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (stepm (S p) e (N.to_nat H') - Kd (S p))) *> den Rt 0inf)))).
  { rewrite den_deathRunsL. cbn [map]. rewrite lin3m2_rcfg.MdeathN_eq.
    rewrite <- mshedBN_eq. rewrite <- (mmemZ_eq (S p) e ltac:(lia)).
    replace (N.to_nat (Z.to_N (mmemZ (S p) e))) with (Z.to_nat (mmemZ (S p) e)) by lia.
    replace (N.to_nat (Z.to_N (stepm (S p) e (N.to_nat H') - Kd (S p))))
      with (Z.to_nat (stepm (S p) e (N.to_nat H') - Kd (S p))) by lia.
    reflexivity. }
  rewrite ED. exact Ht.
Qed.
