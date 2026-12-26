From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3d23_casc lin3d26_walk lin3s_frame lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d31_death.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition keyE (g : nat) : c7 := match g with 0 => c7_e0 | 1 => c7_e1 | 2 => c7_e2 | _ => c7_e3 end.
Lemma keyE_g g : g <= 3 -> c7g (keyE g) = g.
Proof. intro H. destruct g as [|[|[|[|g]]]]; try reflexivity. lia. Qed.
Lemma keyE_T g : c7T (keyE g) = tE.
Proof. destruct g as [|[|[|[|g]]]]; reflexivity. Qed.
Lemma frozen_ls' k l0 m s K : parentL l0 m s K <* rev (c7P k) = ls l0 (lin3c9_glue.c7toks k s ++ K ++ [O; 3 + m]).
Proof.
  unfold parentL. rewrite lin3c9_glue.c7P_ls.
  rewrite lin3c9_glue.base_ls, <- !lin3c9_glue.ls_app, app_assoc. reflexivity.
Qed.
Theorem bc_child P (rho k1 : N) gc W s K l0 n c R : 1 <= P -> (k1 <= rho)%N -> (rho <= LpN (S P) - 1)%N ->
  gc <= 3 ->
  enc (phiEN (S P) (rho - k1)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^c *> R))
  -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE gc) s ++ K ++ [O; 3 + (3 * N.to_nat k1 + n)])) 2
       (enc (phiO P (2 * Lp P - 2))) (tc tE *> R).
Proof.
  intros HP Hk Hr Hg HY HW Hd.
  destruct (phi_jump_N (FE (S P) tE) rho k1 (usedFN (FE (S P) tE) rho k1 + N.of_nat gc) l0 n
              (D7 (Vpl (S P)) (tc tE *> [S0]^^c *> R)) (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk
              ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (usedFN (FE (S P) tE) rho k1 + N.of_nat gc - usedFN (FE (S P) tE) rho k1)%N with (N.of_nat gc)
    in Hj by lia.
  rewrite Nat2N.id, HY in Hj.
  replace (N.to_nat (usedFN (FE (S P) tE) rho k1 + N.of_nat gc))
    with (N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) in Hj by lia.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Hj)|].
  rewrite (Vpl_head P HP) in Hd |- *.
  pose proof (lin3c2_coll7 (keyE gc) l0 (3 * N.to_nat k1 + n) W s K _ tE _ tE c R HW Hd) as Hc.
  rewrite keyE_T, keyE_g in Hc by exact Hg. rewrite frozen_ls' in Hc. exact Hc.
Qed.
Fixpoint dgaps (q : nat) : list nat := match q with O => [] | S j => 6 * Lp (S j) :: dgaps j end.
Lemma Mdeath_cons p n : Mdeath (S p) n = (3 + (3 * (2 * Lp (S p) - 2) + n)) :: Mdeath p 2.
Proof. destruct p; reflexivity. Qed.
Lemma map_S_Mdeath q : map S (Mdeath q 2) = dgaps q.
Proof.
  induction q as [|q IH]; [reflexivity|]. rewrite Mdeath_cons. cbn [map dgaps]. rewrite IH.
  pose proof (Lp_pos (S q)). f_equal. lia.
Qed.
Lemma rs_tail m Ms W r :
  rs (repeat Tp m ++ T1 :: T0 :: lin3d26_walk.body Ms W) r =
  [S0]^^(S m) *> trainR (map S Ms) (mk6 *> rs (tl0 W) r).
Proof.
  rewrite rs_repP. cbn [rs rc]. rewrite <- lin3d26_walk.rs_body.
  change ([S0;S1;S1;S1] *> [S1;S1;S1] *> rs (lin3d26_walk.body Ms W) r) with (S0 >> mk6 *> rs (lin3d26_walk.body Ms W) r).
  rewrite zeros_snoc. reflexivity.
Qed.
Lemma trainR_app A B r : trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|H A IH]; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
Theorem child_resume P l0 Kp np G r : 2 <= P -> Forall (le 2) Kp -> (Kd P <= Z.of_nat G - Uout P)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout P - Kd P)%Z /\
  cfgR (ls l0 (Kp ++ [O; np])) 2 (enc (phiO P (2 * Lp P - 2))) (tc tE *> [S0]^^G *> r) -[tm]->+
  cfgR l0 np (lin3d23_casc.wfold Kp [Tp])
       ([S0]^^(6 * Lp P) *> trainR (dgaps (P - 1) ++ [6]) (DdE *> [S0]^^g' *> r)).
Proof.
  intros HP HK HG.
  destruct (death_casc_E P ltac:(lia) (ls l0 (Kp ++ [O; np])) 2 G r HG) as (g' & Hg' & Hrun).
  exists g'. split; [exact Hg'|].
  eapply progress_evstep_trans; [exact Hrun|].
  rewrite CHr_ls.
  eapply evstep_trans.
  { apply (lin3w_wipe.resume_parent l0 np Kp (dstk (Mdeath P 2)) (repeat Tp 7) _ (Mdeath_le2 P 2) HK eq_refl). }
  rewrite fold_left_app.
  destruct P as [|p]; [lia|]. rewrite Mdeath_cons.
  change (fold_left (fun W t => wstep t W) (dstk ((3 + (3 * (2 * Lp (S p) - 2) + 2)) :: Mdeath p 2)) (repeat Tp 7))
    with (lin3d26_walk.fw (dstk ((3 + (3 * (2 * Lp (S p) - 2) + 2)) :: Mdeath p 2)) (repeat Tp 7)).
  rewrite lin3d26_walk.fw_dstk. cbn [repeat app].
  change (Tp :: ?X) with ([Tp] ++ X).
  change (fold_left (fun W t => wstep t W) Kp ([Tp] ++ ?X)) with (lin3d23_casc.wfold Kp ([Tp] ++ X)).
  rewrite lin3d23_casc.wfold_app by discriminate.
  rewrite <- cfgR_is_cfgr_w. unfold cfgR, CHr. rewrite rs_app, rs_tail.
  change (tl0 [Tp; Tp; Tp; Tp; Tp; Tp; Tp]) with (repeat Tp 6). rewrite lin3w_episodes.rs_rep_nil.
  change ([Tp] ++ []) with [Tp].
  replace (S (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (6 * Lp (S p)) by (pose proof (Lp_pos (S p)); lia).
  rewrite map_S_Mdeath, trainR_app. replace (S p - 1) with p by lia. cbn [trainR]. apply evstep_refl.
Qed.
Definition step : Type := (N * nat * nat * nat * N)%type.
Definition stepb (P : nat) (s G H : N) (st : step) : option N :=
  let '(k1, gc, k2, P2, s2) := st in
  if ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N then
    match iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0]) tE with
    | Some (Y, tE, u) =>
        if rts_eqb Y (enc (phiON P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N
        then Some (H - N.of_nat u)%N else None
    | _ => None
    end
  else None.
Definition finalb (P : nat) (s G : N) (st : step) : option (nat * N * nat) :=
  let '(k1, gc, k2, P2, s2) := st in
  if ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N then
    match iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1 with
    | Some (Y, t1, u) => if rts_eqb Y (enc (phiON P2 s2)) then Some (P2, s2, u) else None
    | _ => None
    end
  else None.
Fixpoint chainb (P : nat) (s G : N) (Hs : list N) (cs : list step) (fin : step) : option (nat * N * nat) :=
  match Hs, cs with
  | H :: Hs', st :: cs' =>
      match stepb P s G H st with
      | Some G' => let '(_, _, _, P2, s2) := st in chainb P2 s2 G' Hs' cs' fin
      | None => None
      end
  | [], [] => finalb P s G fin
  | _, _ => None
  end.
Lemma DdE_ident X gc l0 n g r :
  cfgR l0 n X (tc tE *> [S0]^^gc *> DdE *> [S0]^^g *> r) =
  cfgR l0 n (X ++ dgt gc ++ [T0; T1; T0]) (tc t1 *> [S0]^^g *> r).
Proof.
  change (DdE *> [S0]^^g *> r) with (mk6 *> [S0;S1;S1;S1;S1;S1;S1;S1] *> [S0]^^g *> r).
  rewrite (mark_ident X tE gc (dgt gc ++ [T0]) tE l0 n _ eq_refl).
  unfold cfgR, CHr. rewrite !rs_app. cbn [rs rc tc]. reflexivity.
Qed.
Definition gapsN (q : nat) : list N := map (fun j => (6 * LpN j)%N) (rev (seq 1 q)).
Lemma dgaps_N q : dgaps q ++ [6] = map N.to_nat (gapsN q ++ [6%N]).
Proof.
  unfold gapsN. induction q as [|q IH]; [reflexivity|].
  rewrite seq_S, rev_app_distr. cbn [rev app map dgaps]. rewrite <- IH. f_equal.
  replace (1 + q) with (S q) by lia. rewrite LpN_eq. rewrite N2Nat.inj_mul, Nat2N.id. reflexivity.
Qed.
