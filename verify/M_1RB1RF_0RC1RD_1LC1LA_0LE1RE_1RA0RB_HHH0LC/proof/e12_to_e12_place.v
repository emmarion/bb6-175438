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
Lemma SWQ_eq p : SWQ p = lin3d25_window.SWN p.
Proof.
  unfold SWQ, lin3d25_window.SWN. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, lin3e0_fastphi.LpF_eq.
  reflexivity.
Qed.
Definition KdC := lin3m2_rcfg.death_cost SWQ.
Lemma KdC_eq q : KdC q = lin3m2_rcfg.KdF q.
Proof. apply lin3m2_rcfg.death_cost_eq, SWQ_eq. Qed.
Local Close Scope N_scope.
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
