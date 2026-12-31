(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e17_word.
From L3 Require Import e12_to_e12_place b2_to_s3_walk d18_to_d26_hand e0_to_e0_fastphi b2_to_d1_level2 r2_to_r6_sym r_to_t_count c3_to_d16_seeds.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e17_any.
Import lin3k_phi lin3e15_psi.
Export lin3c1_entry.
Local Open Scope Z_scope.
Lemma ne_len (w w' : list ps) : w <> [] -> length w' = length w -> w' <> [].
Proof. intros H L E. subst w'. destruct w; [congruence|discriminate]. Qed.
End lin3e17_any.

Module lin3e48_abse.
Import lin3e15_psi.
Local Open Scope N_scope.
Fixpoint absI (I : Z) (hs : list N) : Z := match hs with [] => I | h :: hs' => absI (4 * I + 4 - Z.of_N h) hs' end.
End lin3e48_abse.

Module lin3e49_te.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e17_any.
Local Open Scope N_scope.
Definition pb (b : N) : ps := if b =? 0 then pC else if b =? 1 then pD else pDp.
Lemma pb_cases b : b <= 2 -> (b = 0 /\ pb b = pC) \/ (b = 1 /\ pb b = pD) \/ (b = 2 /\ pb b = pDp).
Proof.
  intro H. destruct (N.eq_dec b 0) as [->|]; [left; auto|]. destruct (N.eq_dec b 1) as [->|]; [right; left; auto|].
  right; right. assert (b = 2) by lia. subst. auto.
Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Lemma ident_m w b l n r : b <= 2 ->
  cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat b) *> mk6 *> r) = cfgR l n (regP U (w ++ [pb b])) (tc tE *> r).
Proof.
  intro H. rewrite (mark_ident (regP U w) tE (N.to_nat b) (dt (N.to_nat b) ++ [T0]) tE l n r eq_refl). f_equal.
  unfold regP. rewrite dg_app, !enc_app.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; rewrite <- ?app_assoc; reflexivity.
Qed.
End TE.
Lemma regET_phi P w : okG w -> length w = P -> enc (fst (phiFN (FE P tE) (idx w))) = regP [] w.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite Hb. reflexivity.
Qed.
End lin3e49_te.

Module lin3e51_blife.
Export lin3e12_fall.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry.
Lemma c_contact7 : forall l r, l {{B}}> [0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma contact7 l K Y r :
  CBr l K [] ([S0] *> [S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (3%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  exact (c_contact7 (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
(* The word that a stopped register leaves is a register at its first index. When it wakes, it takes
   one round, and then it dies like every fresh register. *)
Theorem first_life v T p Y U : T = tE \/ T = t1 -> (v = true -> 1 <= p) ->
  encF (ladder v T p) (2 * Lp p - 1) = (Tp :: T1 :: Y, U) ->
  forall l N g r, N + rl (Tp :: T1 :: Y) + tlen U = 8 * Lp p + 4 * p + 3 + closing v T ->
  CBr (base l 2) [3] Y (tc U *> [S0]^^(N + g) *> r) -[tm]->*
  CHr l (frames v p) (lastW v) (lastC v T *> [S0]^^g *> r).
Proof.
  intros HT Hv E l N g r HN. pose proof (Lp_pos p) as L.
  assert (OK : famOK (ladder v T p) /\ maxS (ladder v T p) = 2 * Lp p).
  { unfold ladder. destruct v; split; first [exact HT|exact (Hv eq_refl)|reflexivity]. }
  destruct (phiF_step _ (proj1 OK) (2 * Lp p - 1) ltac:(rewrite (proj2 OK); lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (entry p) in Hc by (unfold entry; lia). rewrite E in Hc. cbn [fst snd] in Hc.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C. pose proof (Bgap_cells v T p Hv) as D. unfold cellsF in D.
  replace (N + g) with (c + (Bgap p + g)) by lia. rewrite zeros_add.
  eapply evstep_trans; [exact (after_gadget (base l 2) Y U _ _ c _ Hc)|].
  pose proof (dies v T p HT Hv l g r) as R. unfold on_level in R.
  destruct (encF (ladder v T p) (entry p)) as [X V]. exact (progress_evstep _ _ _ R).
Qed.
End lin3e51_blife.

Module lin3e51_wake.
Export lin3e12_fall.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e51_blife lin3e17_any.
Local Open Scope nat_scope.
Lemma result_digits K W r v l D : stack_result K W r v -> D <> [] ->
  CHr (ls l (stk D)) K W r -[tm]->* CHr l [] (enc (inc_head D)) v.
Proof.
  intros H HD.
  eapply evstep_trans; [exact (result_run _ _ _ _ (ls l (stk D)) H)|].
  apply (walk_soundr (stk D) [Tp] _ l v).
  - rewrite (walk_stk D [Tp] HD eq_refl). cbn [tl0]. rewrite app_nil_r. reflexivity.
  - exists (@nil rt). right. reflexivity.
Qed.
Lemma result_digit K W r v l D i : stack_result K W r v ->
  CHr (ls l ((i + 2) :: stk D)) K W r -[tm]->* CHr l [] (enc (inc_head (D ++ [i]))) v.
Proof. intro H. rewrite <- stk_snoc. apply result_digits; [exact H|destruct D; discriminate]. Qed.
Lemma result_extra K W r v l D i : stack_result K W r v -> D <> [] ->
  CHr (ls l ((i + 4) :: stk D)) K W r -[tm]->* CHr l [] (enc (inc_head D ++ [i + 2])) v.
Proof.
  intros H HD. replace (i + 4) with (i + 2 + 2) by lia.
  rewrite <- inc_head_app by exact HD. apply result_digit. exact H.
Qed.
Section WK.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
End WK.
End lin3e51_wake.

Module lin3e51_wakef.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_wake.
Local Open Scope N_scope.
Definition fzr (p : nat) : list rt := tl (tl (enc (fst (phiFN (FO p tE) (2 * LpN p - 1))))).
Definition fzB (p : nat) (r : side) : side := [S1]^^7 *> rs (T1 :: fzr p) r.
Definition fzcl (p : nat) : nat := rl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3b1_jump.LpN p - 1)))).
Lemma fzr_eq p : (Tp :: T1 :: fzr p) = enc (phiO p (2 * Lp p - 1)).
Proof.
  unfold fzr.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. cbn [phiF fst]. unfold phiO.
  destruct (2 * Lp p - 1 =? 0)%nat; [reflexivity|]. destruct (2 * Lp p - 1 <=? Lp p)%nat; reflexivity.
Qed.
Lemma fzcl_eq p : fzcl p = rl (Tp :: T1 :: fzr p).
Proof.
  unfold fzcl. rewrite lin3e1b_fastphi2.phiFNW2_eq, fzr_eq.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. reflexivity.
Qed.
Definition bneed (p : nat) : N := 8 * lin3b1_jump.LpN p + 1 - 3 * N.of_nat p.
(* charge p u n g : from the gap g the frozen word of size p takes the n cells that its wake consumes, and leaves a train of size u *)
Definition charge (p u : nat) (n g : N) : Prop :=
  (1 <= u)%nat /\ (u < p -> 2 <= u)%nat /\ n <= g /\ (N.to_nat n + fzcl p = 8 * Lp u + 4 * p + 12)%nat.
(* the closed form of n, where the word has its usual 7 p + 11 cells *)
Lemma charge_width p u g : (fzcl p = 7 * p + 11)%nat -> (1 <= u)%nat -> (u < p -> 2 <= u)%nat -> (p <= S u)%nat ->
  8 * lin3b1_jump.LpN u + 1 - 3 * N.of_nat p <= g -> charge p u (8 * lin3b1_jump.LpN u + 1 - 3 * N.of_nat p) g.
Proof.
  intros W U D S G. unfold charge. rewrite LpN_eq in *.
  pose proof (lin3d18_late.Lp_ge u). lia.
Qed.
End lin3e51_wakef.

Module lin3e88_norm.
Import lin3k_phi lin3s7_blk lin3e17_any.
Lemma nfrz_rw w : (nfrz (rw w) <= nfrz w + 1)%N.
Proof.
  unfold rw. destruct (rnd w) as [[w' c] e] eqn:E. cbn [fst].
  destruct (rnd_law w w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]).
  - destruct (rndc_law w true w' c true Hb E) as (_ & _ & _ & HF & _). cbn [b2n] in HF. lia.
  - lia.
Qed.
Local Open Scope nat_scope.
End lin3e88_norm.

Module lin3e51_sweepv.
Import lin3d25_train lin3d28_dd.
Local Open Scope N_scope.
Inductive sobj := OA (gs : list N) (g : N) | OT (hs : list N) (g : N).
Fixpoint objsV (os : list sobj) (rr : side) : side :=
  match os with
  | [] => rr
  | OA gs g :: t => trainR (map N.to_nat gs) (Dd *> [S0]^^(N.to_nat g) *> objsV t rr)
  | OT hs g :: t => trainR (map N.to_nat hs) (Db *> [S0]^^(N.to_nat g) *> objsV t rr)
  end.
Lemma train_A p g r : train Long p g r = objsV [OA (lin3e17_val.dtsN p) (N.of_nat g)] r.
Proof. cbn [objsV]. rewrite lin3e17_val.dts_dtsN, Nat2N.id. reflexivity. Qed.
End lin3e51_sweepv.

Module lin3e51_vseg.
Import lin3e17_val lin3e48_abse.
Local Open Scope N_scope.
Fixpoint dsegN (q0 m : nat) : list N := match m with O => [] | S m' => 6 * lin3b1_jump.LpN (q0 + m') :: dsegN q0 m' end.
Lemma dtsN_dseg p : dtsN p = dsegN 0 p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN dsegN Nat.add]. rewrite IH. reflexivity. Qed.
Lemma six_L j : 6 * lin3b1_jump.LpN j + 2 = 2 * 4 ^ N.of_nat (S j).
Proof. pose proof (lin3e0_fastphi.LpN_q j). lia. Qed.
Lemma six_LZ j : (Z.of_N (6 * lin3b1_jump.LpN j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof.
  pose proof (six_L j) as H. apply (f_equal Z.of_N) in H.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 2) with 2%Z in H. change (Z.of_N 4) with 4%Z in H.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. lia.
Qed.
Lemma absI_dseg q0 m : forall I,
  (15 * absI I (dsegN q0 m) = 15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1))%Z.
Proof.
  induction m as [|m IH]; intro I; [cbn [dsegN absI]; change (4 ^ Z.of_nat 0)%Z with 1%Z; lia|].
  cbn [dsegN absI]. rewrite IH, six_LZ, Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  ring.
Qed.
Definition absIseg (q0 m : nat) (I : Z) : Z :=
  ((15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1)) / 15)%Z.
Lemma absIseg_eq q0 m I : absIseg q0 m I = absI I (dsegN q0 m).
Proof. unfold absIseg. rewrite <- absI_dseg, Z.mul_comm. apply Z.div_mul. lia. Qed.
End lin3e51_vseg.

Module lin3e58_hand.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry.
Lemma c_base2 : forall l r, l <* <[1;1;0] {{B}}> [1;0] *> r -[tm]->* l <* <[1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma base2 l K R r : CBr l (2 :: K) [] ([S1] *> rs (T1 :: R) r) -[tm]->* CBr (base (ls l K) 2) [3] R r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  exact (c_base2 (ls l K) ([S1;S1;S1] *> rs R r)).
Qed.
(* the cells that the register behind a frozen base spends on its first round *)
Definition hcost (p : nat) : nat :=
  lin3b1_jump.cdiff (enc (phiO (p - 1) (2 * Lp (p - 1) - 2))) t1 (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) t1.
Lemma woken_round p : 2 <= p ->
  roundT (enc (phiO (p - 1) (2 * Lp (p - 1) - 2))) t1 = Some (enc (phiO (p - 1) (2 * Lp (p - 1) - 3)), t1, hcost p).
Proof.
  intro Hp. pose proof (Lp_ge5 (p - 1) ltac:(lia)).
  destruct (conjO (p - 1) (2 * Lp (p - 1) - 2) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp (p - 1) - 2 - 1) with (2 * Lp (p - 1) - 3) in Hc by lia.
  unfold hcost. rewrite <- (lin3b1_jump.roundT_c _ _ _ _ _ Hc). exact Hc.
Qed.
End lin3e58_hand.

Module lin3e54_endl.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_wakef.
Local Open Scope N_scope.
Definition fzcellsW (p : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (T1 :: tl (tl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3b1_jump.LpN p - 1)))))).
Lemma fzcellsW_eq p r : fzcellsW p *> r = fzB p r.
Proof.
  unfold fzcellsW, fzB, fzr. rewrite lin3e1b_fastphi2.phiFNW2_eq, rs_flat, Str_app_assoc. reflexivity.
Qed.
End lin3e54_endl.
