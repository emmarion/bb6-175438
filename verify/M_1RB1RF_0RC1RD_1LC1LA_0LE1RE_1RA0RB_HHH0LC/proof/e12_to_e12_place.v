(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 e9_to_e16_pi
 r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s6_kd.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d25_window lin3d27_death lin3b2_rle lin3b2_sim lin3b2_fast
 lin3e0_sim7 lin3m3_child lin3s8_bor.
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

Definition try_child10 (c : rcfg) : option (rcfg * N) := try_child9F lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC c.
Theorem try_child10_sound c c' k : try_child10 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. exact (try_child9F_sound _ _ _ c c' k). Qed.
End lin3s6_kd.

Module lin3e12_place.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death
 lin3d40_hp lin3m1_shed lin3d44_partial lin3e9_unit.
Definition dtr (P : nat) : list nat := map Datatypes.S (List.tl (Mdeath P 2)).
Lemma Mdeath_hd P : 1 <= P -> List.hd 0%nat (Mdeath P 2) = 6 * Lp P - 1.
Proof.
  intro HP. destruct P as [|[|p]]; [lia|reflexivity|].
  change (Mdeath (S (S p)) 2) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + 2)) :: Mdeath (S p) 2). cbn [List.hd].
  pose proof (Lp_pos (S (S p))). lia.
Qed.
Lemma dtr_S p : dtr (S (S p)) = 6 * Lp (S p) :: dtr (S p).
Proof.
  unfold dtr. change (Mdeath (S (S p)) 2) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + 2)) :: Mdeath (S p) 2). cbn [List.tl].
  destruct p as [|p'].
  - reflexivity.
  - change (Mdeath (S (S p')) 2) with ((3 + (3 * (2 * Lp (S (S p')) - 2) + 2)) :: Mdeath (S p') 2). cbn [map List.tl].
    f_equal. pose proof (Lp_pos (S (S p'))). lia.
Qed.
Theorem e12_place P s n G l0 R : 1 <= P -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s <= G)%N ->
  (Uout P + Kd P <= Z.of_N (G - bOf (S P) s))%Z ->
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R) -[tm]->+
  ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n] {{C}}>
    [S1] *> [S0]^^(6 * Lp P + 2) *>
      trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (Z.of_N (G - bOf (S P) s) - Uout P - Kd P)) *> R).
Proof.
  intros HP Hs Hb Hr.
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) R (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  replace (S P - 1) with P in R1 by lia.
  eapply evstep_progress_trans; [exact R1|].
  set (r := (G - bOf (S P) s)%N) in *.
  set (lb := ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]).
  pose proof (train_free_x P (Z.of_N r - Uout P) (N.to_nat r) lb [] [] 2 R HP (Forall_nil _) ltac:(lia) ltac:(lia)) as T.
  change (fresh P) with (2 * Lp P - 2) in T. cbn [app] in T.
  change (ls lb []) with lb in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd P HP) in T.
  change (fw [] (repeat Tp (S (6 * Lp P - 1)))) with (repeat Tp (S (6 * Lp P - 1))) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite !rs_rep in T. fold (dtr P) in T.
  pose proof (Lp_pos P) as HL.
  replace (S (6 * Lp P - 1)) with (6 * Lp P) in T by lia.
  replace ([S1; S0] *> [S0] ^^ (6 * Lp P) *> [S0] *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (Z.of_N r - Uout P - Kd P) *> R))
    with ([S1] *> [S0] ^^ (6 * Lp P + 2) *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (Z.of_N r - Uout P - Kd P) *> R)) in T.
  { exact T. }
  rewrite zeros_r. replace (6 * Lp P + 2) with (S (S (6 * Lp P))) by lia. reflexivity.
Qed.
Lemma sixL p : (6 * LpN p + 2 = 2 * 4 ^ N.of_nat (S p))%N.
Proof. rewrite pow4_Lp. lia. Qed.
Definition placeB (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOf (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOf (S P) s) - lin3d25_window.UoN P - lin3s6_kd.KdC P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Theorem e12_placeB P s n G g l0 R : 1 <= P -> placeB P s G = Some g ->
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R) -[tm]->+
  ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n] {{C}}>
    [S1] *> [S0]^^(6 * Lp P + 2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> R).
Proof.
  intros HP H. unfold placeB in H.
  destruct ((s <=? 2 * LpN (S P)) && (bOf (S P) s <=? G))%N eqn:E; [|discriminate].
  apply andb_prop in E as [E1 E2]. apply N.leb_le in E1, E2. cbv zeta in H.
  rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq in H.
  destruct (Z.leb_spec 0 (Z.of_N (G - bOf (S P) s) - Uout P - Kd P)) as [Hy|]; [|discriminate].
  injection H as <-. rewrite Z_N_nat.
  exact (e12_place P s n G l0 R HP E1 E2 ltac:(lia)).
Qed.
End lin3e12_place.
