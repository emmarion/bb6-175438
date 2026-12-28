(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c5_to_m1_frame d18_to_d26_hand d20_to_d32_climb e0_to_e0_fastphi
 e1b_to_e1b_sim8 r_to_t_count s_frame_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d25_window.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d18_frame lin3d25_comp.
Local Open Scope Z_scope.
Definition SWN (p : nat) : nat := dsum (dg (blkFast p (LpN p - 1))).
Lemma SWN_eq p : SWN p = SW p.
Proof.
  unfold SWN, SW. rewrite blkFast_eq. replace (LpN p - 1)%N with (N.of_nat (Lp p - 1)).
  - rewrite blkN_eq. reflexivity.
  - rewrite LpN_eq. pose proof (Lp_pos p). lia.
Qed.
Definition TN (P : nat) : Z := 3 * Z.of_nat P + 2 + (Z.of_nat (SWN P) - Z.of_nat P).
Lemma TN_eq P : TN P = Tthr P.
Proof. unfold TN, Tthr, e. rewrite SWN_eq. reflexivity. Qed.
Definition dN (p : nat) : Z := 2 + Z.of_nat (SWN (S p)) - Z.of_nat (SWN p).
Lemma dN_eq p : dN p = delta p.
Proof. unfold dN, delta. rewrite !SWN_eq. reflexivity. Qed.
Definition UoN (P : nat) : Z := Z.of_N (usedFN (FO P t1) (2 * LpN P - 2) (2 * LpN P - 2)).
Lemma UoN_eq P : UoN P = Uout P.
Proof.
  unfold UoN, Uout, UO.
  assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO P t1) (2 * Lp P - 2) HF ltac:(cbn [maxS]; lia)) as HU. unfold encF in HU. cbn [phiF fst snd] in HU.
  rewrite HU. replace (2 * LpN P - 2)%N with (N.of_nat (2 * Lp P - 2)) by (rewrite LpN_eq; lia).
  rewrite usedFN_eq. lia.
Qed.
End lin3d25_window.

Module lin3d28_dd.
Import lin3r_rules lin3r_round lin3t_round.
Lemma c_dd : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;1;1;0;0;0;0] *> r -[tm]->*
                         l <* <[0] {{C}}> [1;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Definition Dd : list Sym := [S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S0;S1;S1].
Definition ddend (K : list nat) : option (list rt) :=
  match K with 2 :: s :: K' => walk (2 :: 2 :: 2 :: 3 :: S s :: K') [Tp; Tp; T1; T0] | _ => None end.
Definition ddcontact (X : list rt) : option (list rt) :=
  match X with
  | Tp :: T1 :: W => match sweepE [3] W with End K => ddend K | _ => None end
  | _ => None
  end.
Lemma ddend_sound K Y l r : ddend K = Some Y ->
  CBr l K [] ([1;0;0] *> Dd *> [0;0;0;0] *> r) -[tm]->* CHr l [] Y r.
Proof.
  intro H. destruct K as [|[|[|[|t]]] K]; try discriminate. destruct K as [|s K]; try discriminate.
  cbn [ddend] in H.
  eapply evstep_trans; [apply st_merge1|].
  change ([1] *> Dd *> [0;0;0;0] *> r) with (rs [T0;T0;T0;T0] ([1;0;1;1;0;0;0;0] *> r)).
  do 4 (eapply evstep_trans; [apply st_T0r|]).
  eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ H); eexists; right; reflexivity].
  unfold CBr, CHr. cbn [rs rc ls].
  change ((ls l (3 :: S s :: K) <* [1]^^2 <* [0]) <* [1]^^2 <* [0])
    with ((ls l (3 :: S s :: K) <* [1]^^2) <* <[0;1;1;0]).
  eapply evstep_trans; [apply c_dd|].
  cbn [ls]. apply evstep_refl.
Qed.
Theorem dd_sound X Y l0 n r : ddcontact X = Some Y ->
  cfgR l0 n X (tc t1 *> [0;0] *> Dd *> [0;0;0;0] *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc tE *> r).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [ddcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
  apply (ddend_sound K Y _ r H).
Qed.
End lin3d28_dd.

Module lin3d28_aend.
Import lin3t_round lin3k_phi.
Local Open Scope nat_scope.
Lemma ovfE4 P T : T = tE \/ T = t1 ->
  exists c, c <= 4 /\ roundT (enc (phiE P 0)) T = Some (enc (3 :: dg (blk P (Lp P - 1)) ++ [0]), T, c).
Proof.
  intros HT. destruct (rnd_blk P 0 (Lp_pos P)) as [e He].
  pose proof (bridge [] (blk P 0) T (Forall_nil _) HT) as HB. rewrite He in HB. cbn [app] in HB.
  exists (if e then 4 else 0). split; [destruct e; lia|]. unfold phiE. exact HB.
Qed.
End lin3d28_aend.

Module lin3m2_ahalf.
Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d28_aend.
Local Open Scope nat_scope.
Lemma len_flat X : length (flat X) = rl X.
Proof.
  induction X as [|x X IH]; [reflexivity|]. unfold flat in *. cbn [flat_map rl].
  rewrite length_app, rl_rc, IH. reflexivity.
Qed.
Definition cOv (Pb : nat) : nat := match roundT (enc (phiE Pb 0)) tE with Some (_, _, c) => c | None => 0 end.
Definition WOv (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blk Pb (Lp Pb - 1)) ++ [0])).
Lemma cOv_spec Pb : cOv Pb <= 4 /\
  roundT (enc (phiE Pb 0)) tE = Some (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0]), tE, cOv Pb).
Proof. destruct (ovfE4 Pb tE (or_introl eq_refl)) as (c & Hc & HO). unfold cOv. rewrite HO. auto. Qed.
Theorem bc_ovf_x Pb rho l K n g r : rho < Lp Pb ->
  cfgR (ls l K) n (enc (phiE Pb rho)) (tc tE *> [S0]^^(usedF (FE Pb tE) rho rho + cOv Pb + g) *> r) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + n)))) (WOv Pb *> [S0]^^g *> r).
Proof.
  intro Hr. destruct (cOv_spec Pb) as (Hc & HO).
  assert (HF : famOK (FE Pb tE)) by (left; reflexivity).
  destruct (phi_jump (FE Pb tE) rho rho (cOv Pb + g) (ls l K) n r HF ltac:(cbn [maxS]; lia) (le_n rho)) as [t [_ Ht]].
  replace (rho - rho) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
  rewrite <- Nat.add_assoc.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|].
  rewrite (zeros_split (cOv Pb)).
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ (ls l K) (3 * rho + n) ([S0]^^g *> r) HO)|].
  change (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0])) with (Tp :: Tp :: T1 :: enc (dg (blk Pb (Lp Pb - 1)) ++ [0])).
  rewrite cfgR_is_cfgr_w. unfold WOv. rewrite Str_app_assoc, <- rs_flat.
  exact (lin3w_episodes.ovf_pp_wipe l K (3 + (3 * rho + n)) _ ([S0]^^g *> r)).
Qed.
Lemma ovf_N PE rho l K n (G g : N) r : (rho < LpN PE)%N -> (usedFN (FE PE tE) rho rho + N.of_nat (cOv PE) + g = G)%N ->
  cfgR (ls l K) n (enc (fst (phiFN (FE PE tE) rho))) (tc tE *> [S0]^^(N.to_nat G) *> r) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * N.to_nat rho + n)))) (WOv PE *> [S0]^^(N.to_nat g) *> r).
Proof.
  intros Hr <-. rewrite LpN_eq in Hr. rewrite <- (N2Nat.id rho), phiFN_eq, usedFN_eq, !N2Nat.id.
  pose proof (bc_ovf_x PE (N.to_nat rho) l K n (N.to_nat g) r ltac:(lia)) as R.
  replace (N.to_nat (N.of_nat (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho)) + N.of_nat (cOv PE) + g))
    with (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + cOv PE + N.to_nat g) by lia. exact R.
Qed.
End lin3m2_ahalf.

Module lin3d40_bridge.
Import lin3b2_rle lin3d28_dd.
Local Open Scope nat_scope.
Lemma den_cons1 b n L r : den ((b, n) :: L) r = [b]^^(N.to_nat n) *> den L r.
Proof. reflexivity. Qed.
Lemma den_Dd r : den [(S1, 12%N); (S0, 1%N); (S1, 2%N)] r = Dd *> r.
Proof. reflexivity. Qed.
End lin3d40_bridge.

Module lin3d26_orbit.
Import lin3d26_walk.
Local Open Scope nat_scope.
Lemma startsPO'_fw K W : Forall (le 2) K -> lin3w_wipe.startsPO' W = true -> lin3w_wipe.startsPO' (fw K W) = true.
Proof.
  revert W. induction K as [|t K IH]; intros W HK HW; [exact HW|].
  inversion HK; subst. rewrite fw_cons. apply IH; [assumption|]. apply lin3w_wipe.startsPO'_wstep. assumption.
Qed.
End lin3d26_orbit.

Module lin3d40_hp.
Import lin3r_rules lin3r_round lin3c3_marker lin3d25_train lin3d26_debris lin3d26_walk lin3d26_orbit.
Local Open Scope nat_scope.
Lemma fw_app_r K : forall A V, A <> [] -> fw K (A ++ V) = fw K A ++ V.
Proof.
  induction K as [|t K IH]; intros A V HA; [reflexivity|].
  rewrite !fw_cons. unfold wstep. rewrite (tl0_app A V HA).
  replace (repeat Tp (t - 2) ++ T1 :: tl0 A ++ V) with ((repeat Tp (t - 2) ++ T1 :: tl0 A) ++ V)
    by (rewrite <- app_assoc; reflexivity).
  apply IH. intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Theorem walk_dstk_x m Ms K1 K' W l r : lin3w_wipe.startsPO' W = true -> Forall (le 2) K1 ->
  lin3w_wipe.CHr l (dstk (m :: Ms) ++ K1 ++ K') W r -[tm]->*
  ls l K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S m))) ([S0] *> trainR (map S Ms) (mk6 *> rs (tl0 W) r)).
Proof.
  intros HW HK. rewrite app_assoc.
  eapply evstep_trans; [apply walk_stack; [apply Forall_app; split; [apply dstk_ge2 | exact HK] | exact HW]|].
  unfold lin3w_wipe.CHr. rewrite lin3d26_walk.fw_app, fw_dstk, (fw_app_r K1 (repeat Tp (S m)) (T1 :: T0 :: body Ms W)) by discriminate.
  rewrite rs_app. cbn [rs rc]. rewrite <- rs_body.
  apply evstep_refl.
Qed.
Theorem walk_top_dstk_x Ktop m Ms K1 K' W l r : Forall (le 2) Ktop -> Forall (le 2) K1 -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr l (Ktop ++ dstk (m :: Ms) ++ K1 ++ K') W r -[tm]->*
    ls l K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S m))) ([S0] *> trainR (map S Ms) (mk6 *> rs (tl0 (fw Ktop W)) r)).
Proof.
  intros HT HK HW. eapply evstep_trans; [apply walk_stack; [exact HT | exact HW]|].
  exact (walk_dstk_x m Ms K1 K' (fw Ktop W) l r (lin3d26_orbit.startsPO'_fw Ktop W HT HW) HK).
Qed.
Lemma rs_rep m X : rs (repeat Tp m) X = [S0]^^m *> X.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat rs rc]. rewrite IH. reflexivity. Qed.
Lemma zeros_r m X : [S0]^^m *> [S0] *> X = [S0]^^(S m) *> X.
Proof. change ([S0] *> X) with (S0 >> X). rewrite lin3w_episodes.zeros_snoc'. reflexivity. Qed.
End lin3d40_hp.

Module lin3d44_partial.
Import lin3k_phi.
Local Open Scope nat_scope.
Definition fresh (P : nat) : nat := 2 * Lp P - 2.
End lin3d44_partial.

Module lin3m1_shed.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d25_comp lin3d25_train lin3d26_debris
 lin3d44_partial lin3d26_walk lin3d27_death lin3d40_hp.
Local Open Scope nat_scope.
Definition mS (s0 n : nat) : nat := 3 + (3 * s0 + n).
Theorem shed_x P s0 (y : Z) G h l0 n r : 1 <= P -> s0 <= 2 * Lp (S P) ->
  Z.of_nat G = (UO (S P) t1 s0 + y)%Z -> Z.of_nat h = (Uout P + y - Kturn P)%Z ->
  cfgR l0 n (enc (phiO (S P) s0)) (tc t1 *> [S0]^^G *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + mS s0 n]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hs0 HG Hh. unfold fresh, mS. rewrite <- shed_base_ls.
  destruct (shed_margin P t1 h l0 (3 * s0 + n) r (or_intror eq_refl) HP) as (c & Hsh & Hc).
  assert (HF : famOK (FO (S P) t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO (S P) t1) s0 HF ltac:(cbn [maxS]; lia)) as HU. unfold encF in HU. cbn [phiF fst snd] in HU.
  assert (EG : G = usedF (FO (S P) t1) s0 s0 + (c + h)).
  { unfold Uout, UO, Kturn, muZ in *. rewrite HU in HG. lia. }
  subst G.
  destruct (phi_jump (FO (S P) t1) s0 s0 (c + h) l0 n r HF ltac:(cbn [maxS]; lia) (le_n _)) as [t [_ Ht]].
  replace (s0 - s0) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|].
  exact Hsh.
Qed.
Definition mE (P : nat) (e : Z) : Z := (2 ^ muZ P - cA P - 3 * e - 1)%Z.
Lemma contact_unique P s s' (u : Z) : 1 <= s <= 2 * Lp P -> 1 <= s' <= 2 * Lp P ->
  UO P t1 s = u -> UO P t1 (s - 1) = (u - 4)%Z -> UO P t1 s' = u -> UO P t1 (s' - 1) = (u - 4)%Z -> s = s'.
Proof.
  intros Hs Hs' H1 H2 H3 H4. destruct (Nat.lt_trichotomy s s') as [Hl|[E|Hl]]; [|exact E|].
  - pose proof (lin3d18_late.UO_mono P s (s' - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (lin3d18_late.UO_mono P s' (s - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma dstk_app' A B : dstk (A ++ B) = dstk B ++ dstk A.
Proof. induction A as [|a A IH]; cbn [app dstk]; [rewrite app_nil_r; reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
Lemma startsPO_7 : lin3w_wipe.startsPO' (repeat Tp 7) = true.
Proof. reflexivity. Qed.
Lemma Mdeath_cons P n : 1 <= P -> exists m Ms, Mdeath P n = m :: Ms.
Proof. intro HP. destruct P as [|[|p]]; [lia| |]; eexists; eexists; reflexivity. Qed.
Definition wlist (Ms0 : list nat) (P n : nat) : list nat := Ms0 ++ Mdeath P n.
Theorem death_walk P lb K1 K' Ms0 n h' R : 1 <= P -> Forall (le 2) K1 -> (Kd P <= Z.of_nat h' - Uout P)%Z ->
  cfgR (ls (ls lb (K1 ++ K')) (dstk Ms0)) n (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h' *> R) -[tm]->+
  ls lb K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S (hd 0 (wlist Ms0 P n)))))
    ([S0] *> trainR (map S (tl (wlist Ms0 P n)))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (Z.of_nat h' - Uout P - Kd P)) *> R))).
Proof.
  intros HP HK HR.
  destruct (death_casc_exact P HP (ls (ls lb (K1 ++ K')) (dstk Ms0)) n h' R HR) as (g' & Hg' & Hd).
  replace (Z.to_nat (Z.of_nat h' - Uout P - Kd P)) with g' by lia.
  unfold fresh. eapply progress_evstep_trans; [exact Hd|].
  rewrite !CHr_ls, <- dstk_app'. fold (wlist Ms0 P n).
  assert (HW : exists m Ms, wlist Ms0 P n = m :: Ms).
  { unfold wlist. destruct Ms0 as [|m Ms]; [apply Mdeath_cons, HP|]. exists m, (Ms ++ Mdeath P n). reflexivity. }
  destruct HW as (m & Ms & ->). cbn [hd tl].
  change (dstk (m :: Ms) ++ K1 ++ K') with ([] ++ dstk (m :: Ms) ++ K1 ++ K').
  exact (walk_top_dstk_x [] m Ms K1 K' (repeat Tp 7) lb (Ddeath *> [S0]^^g' *> R) (Forall_nil _) HK startsPO_7).
Qed.
Theorem train_free_x Q (y : Z) G lb K1 K' n R : 1 <= Q -> Forall (le 2) K1 ->
  Z.of_nat G = (Uout Q + y)%Z -> (Kd Q <= y)%Z ->
  cfgR (ls lb (K1 ++ K')) n (enc (phiO Q (fresh Q))) (tc t1 *> [S0]^^G *> R) -[tm]->+
  ls lb K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S (hd 0 (wlist [] Q n)))))
    ([S0] *> trainR (map S (tl (wlist [] Q n)))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (y - Kd Q)) *> R))).
Proof.
  intros HQ HK HG Hy. replace (Z.to_nat (y - Kd Q)) with (Z.to_nat (Z.of_nat G - Uout Q - Kd Q)) by (f_equal; lia).
  apply (death_walk Q lb K1 K' [] n G R HQ HK). lia.
Qed.
End lin3m1_shed.

Module lin3d39_inst.
Import lin3t_round lin3b1_jump lin3d14_kappa lin3d25_comp lin3d25_window lin3d32_rho lin3d32_climb.
Local Open Scope Z_scope.
Definition c1N (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SWN P) + 4.
Lemma c1N_eq P : (1 <= P)%nat -> c1 P = c1N P.
Proof. intro HP. rewrite c1_formula by exact HP. unfold c1N. rewrite SWN_eq. reflexivity. Qed.
Definition betaN (P : nat) : Z := c1N (S P) - 4 * c1N P + 4.
Lemma betaN_eq P : (1 <= P)%nat -> beta (FO P t1) = betaN P.
Proof. intro HP. rewrite beta_c1 by exact HP. unfold betaN. rewrite !c1N_eq by lia. reflexivity. Qed.
Definition cAN (P : nat) : Z := dN P - betaN P.
Lemma cAN_eq P : (1 <= P)%nat -> cA P = cAN P.
Proof. intro HP. unfold cA, cAN. rewrite dN_eq, betaN_eq by exact HP. reflexivity. Qed.
End lin3d39_inst.

Module lin3s2_train.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp lin3d25_train
 lin3d26_debris lin3b2_fast.
Definition mmem (P : nat) (e : Z) : nat := Z.to_nat (2 ^ muZ P - cA P - 3 * e - 1).
Lemma comp1 P l0 (e : Z) (H : nat) r : (1 <= P)%nat -> (e <= - Tthr P)%Z -> Z.even e = true ->
  (0 <= Uout P + e)%Z -> (0 <= stepm P e H + Uout P)%Z ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> mk6 *> [S0]^^H *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + mmem P e]) 2 (enc (phiO P (2 * Lp P - 2)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout P + stepm P e H)) *> r).
Proof.
  intros HP Hc Hev HG Hh.
  set (h := Z.to_nat (stepm P e H + Uout P)).
  assert (Hhz : Z.of_nat h = (stepm P e H + Uout P)%Z) by (unfold h; rewrite Z2Nat.id; lia).
  assert (HG0 : (0 <= UO P t1 (2 * Lp P - 2) + e)%Z) by (unfold Uout in HG; lia).
  destruct (comp_exact_even P (2 * Lp P - 2) e l0 2 h r HP ltac:(lia) HG0 Hc Hev)
    as (G' & H' & m & HG' & HH' & Hrun & Hm).
  assert (EG : G' = Z.to_nat (Uout P + e)) by (unfold Uout; lia). subst G'.
  assert (EH : H' = H).
  { pose proof (nextm_Hblank P e 0 h) as E. rewrite <- HH' in E. unfold stepm in Hhz.
    unfold nextm in E, Hhz. lia. }
  subst H'.
  assert (Em : m = mmem P e).
  { pose proof (kap_eq P HP) as K. unfold mmem. unfold Vreg in *. lia. }
  subst m. rewrite shed_base_ls in Hrun.
  replace (Z.to_nat (Uout P + stepm P e H)) with h by (unfold h; f_equal; lia).
  exact Hrun.
Qed.
Definition stepZ (U C W : Z) (e : Z) (H : N) : Z := (4 * e + (Z.of_N H - W) + C)%Z.
Definition pw2 (P : nat) : Z := Z.shiftl 1 (Z.of_nat (2 * P + 3)).
Lemma pw2_eq P : pw2 P = (2 ^ muZ P)%Z.
Proof. unfold pw2, muZ. rewrite Z.shiftl_1_l. reflexivity. Qed.
Definition memP (Dg : list nat) : nat := Nat.div2 (length Dg - 3).
Definition memOK (P : nat) (Dg : list nat) : bool :=
  Nat.leb 1 P && list_nat_eqb Dg (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)).
Lemma memOK_eq P Dg : memOK P Dg = true -> (1 <= P)%nat /\ Dg = phiO P (2 * Lp P - 2).
Proof.
  unfold memOK. intro H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1.
  apply list_nat_eqb_eq in H2. split; [exact H1|]. rewrite H2.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (2 * N.of_nat (Lp P) - 2)%N with (N.of_nat (2 * Lp P - 2)) by lia.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P t1) (N.of_nat (2 * Lp P - 2))) as E.
  rewrite phiFN_eq in E. unfold phiF, lin3e1b_fastphi2.phiFNW2 in E. injection E as E. exact E.
Qed.
End lin3s2_train.

Module lin3m2_rcfg.
Import lin3k_phi lin3b1_jump lin3d14_kappa lin3d25_train lin3d32_rho lin3d32_climb lin3d27_death.
Definition c1F (P : nat) : Z := (2 * Z.of_nat P + Z.of_nat (dsum (dg (blkFast P (LpN P - 1)))) + 4)%Z.
Lemma c1F_eq P : (1 <= P)%nat -> c1F P = c1 P.
Proof.
  intro HP. rewrite c1_formula by exact HP. unfold c1F. f_equal. f_equal. f_equal.
  unfold SW. rewrite blkFast_eq.
  replace (LpN P - 1)%N with (N.of_nat (Lp P - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Definition SWF (p : nat) : nat := dsum (dg (blkFast p (LpN p - 1))).
Lemma SWF_eq p : SWF p = SW p.
Proof.
  unfold SWF, SW. rewrite blkFast_eq.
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
End lin3m2_rcfg.

Module lin3d31_orbit.
Import lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Lemma phiE_N P (x : N) : phiE P (N.to_nat x) = phiEN P x.
Proof.
  change (phiE P (N.to_nat x)) with (fst (phiF (FE P tE) (N.to_nat x))).
  rewrite <- phiFN_eq, N2Nat.id. reflexivity.
Qed.
Lemma phiO_N P (x : N) : phiO P (N.to_nat x) = phiON P x.
Proof.
  change (phiO P (N.to_nat x)) with (fst (phiF (FO P tE) (N.to_nat x))).
  rewrite <- phiFN_eq, N2Nat.id. reflexivity.
Qed.
End lin3d31_orbit.

Module lin3m1_uchild.
Import lin3r_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_lock lin3d28_climb.
Local Open Scope nat_scope.
Theorem climb_canon_u P s0 (e : Z) : 1 <= P -> s0 <= 2 * Lp P -> (0 <= UO P t1 s0 + e)%Z ->
  (e < 0)%Z -> Z.even e = true -> CanonC P e ->
  exists G s2 k, Z.of_nat G = (UO P t1 s0 + e)%Z /\ s2 <= 2 * Lp (S P) /\
    (UO (S P) t1 s2 = - 4 * e + beta (FO P t1) - 4)%Z /\
    forall l0 n G' r, cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^(4 + G') *> r) -[tm]->+
                      cfgR l0 (k + n) (enc (phiO (S P) s2)) (tc t1 *> [S0]^^G' *> r).
Proof.
  intros HP Hs0 HG Hneg Hev HC.
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg HG) as (s & Hs & Hg & HU1 & HR).
  set (g := Z.to_nat (UO P t1 s + e)).
  assert (Hgz : Z.of_nat g = (UO P t1 s + e)%Z) by (unfold g; rewrite Z2Nat.id; lia).
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s0 - (s0 - s)) with s by lia; reflexivity).
  destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (Hg02 : g = 0 \/ g = 2).
  { apply Z.even_spec in Hev. destruct Hev as [j Hj]. unfold UO in Hgz. lia. }
  destruct (HC s ltac:(lia) ltac:(lia) HR) as (s2 & Hs2 & HM). fold g in HM.
  destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HX & HsW).
  rewrite HX in HM.
  pose proof (mk1_cells W K g _ HsW ltac:(lia) HM) as HCl. rewrite <- HX in HCl.
  destruct (marker_t1 W K g 0inf 0 0inf HsW ltac:(lia)) as (Y' & HM' & _ & HQ & _).
  rewrite HM in HM'. inversion HM'; subst Y'. clear HM'. rewrite <- HX in HQ.
  pose proof (Ul_contact P (enc (phiO P s)) _ g (ndig_phiO P s) HQ HCl) as HUc.
  exists (usedF (FO P t1) s0 (s0 - s) + g), s2, (3 + 3 * (s0 - s)).
  split; [rewrite Nat2Z.inj_add, Hused, Hgz; lia|].
  split; [exact Hs2|].
  split.
  - unfold UO at 1. rewrite HUc. fold (UO P t1 s).
    replace (UO P t1 s) with (Z.of_nat g - e)%Z by lia.
    destruct Hg02 as [-> | ->]; cbn [dq1]; lia.
  - intros l0 n G' r. apply jump_then; [lia | lia |].
    destruct (marker_t1 W K g l0 (3 * (s0 - s) + n) ([S0]^^G' *> r) HsW ltac:(lia)) as (Y' & HM' & Hst & _).
    rewrite HM in HM'. inversion HM'; subst Y'. clear HM'. rewrite <- HX in Hst.
    replace (3 + 3 * (s0 - s) + n) with (3 + (3 * (s0 - s) + n)) by lia.
    rewrite (zeros_split 4). exact Hst.
Qed.
End lin3m1_uchild.

Module lin3m2_reent.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp
 lin3d25_train lin3d26_debris lin3d28_climb lin3d44_partial lin3m2_ahalf.
Local Open Scope nat_scope.
Theorem climb1_width P s0 (e : Z) G0 s2 k :
  (forall l0 n G' r, cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G0 *> mk6 *> [S0]^^(4 + G') *> r) -[tm]->+
                     cfgR l0 (k + n) (enc (phiO (S P) s2)) (tc t1 *> [S0]^^G' *> r)) ->
  k + rl (enc (phiO (S P) s2)) = rl (enc (phiO P s0)) + G0 + 10.
Proof.
  intro H.
  pose proof (lin3m1_frame.cfgR_width_p tm [] [] 0 k (enc (phiO P s0)) (enc (phiO (S P) s2))
                (tc t1 ++ [S0]^^G0 ++ mk6 ++ [S0;S0;S0;S0]) (tc t1)) as W.
  rewrite !length_app, lin3m1_frame.lpow_len0, !len_flat in W. cbn [length mk6 lin3m1_frame.Lc] in W.
  enough (R : forall l0 r, cfgR (ls l0 []) 0 (enc (phiO P s0)) ((tc t1 ++ [S0]^^G0 ++ mk6 ++ [S0;S0;S0;S0]) *> r) -[tm]->+
                           cfgR (ls l0 []) k (enc (phiO (S P) s2)) (tc t1 *> r))
    by (specialize (W R); change (@length Sym) with (@length sym) in *; lia).
  intros l0 r. cbn [ls]. rewrite !Str_app_assoc. rewrite <- (Nat.add_0_r k).
  exact (H l0 0 0 r).
Qed.
Definition mReZ (P : nat) (e : Z) (H0 : nat) : Z :=
  (Z.of_nat (rl (enc (phiO P (fresh P)))) + (Uout P + e) + 12 + Z.of_nat (tlen t1) +
   (- 4 * e + beta (FO P t1) - 4) - 3 * cstep P e H0 + Fc (S P))%Z.
Definition mRe (P : nat) (e : Z) (H0 : nat) : nat := Z.to_nat (mReZ P e H0).
Theorem reent_step_x P (e : Z) H0 H1 l0 r : 1 <= P -> (0 <= Uout P + e)%Z ->
  ClimbOK P e [H0] -> TrainOK (S P) (cstep P e H0) [H1] ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR [H0; H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e H0]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + stepm (S P) (cstep P e H0) H1)) *> r).
Proof.
  intros HP HU HC HT.
  destruct HC as (Hneg & Hev & HCC & HH & _).
  destruct (lin3m1_uchild.climb_canon_u P (fresh P) e HP ltac:(unfold fresh; lia) ltac:(unfold Uout, fresh in *; lia)
              Hneg Hev HCC) as (G0 & s2 & k & HG0 & Hs2 & HUs & Hrun).
  pose proof (climb1_width P (fresh P) e G0 s2 k Hrun) as Wk.
  destruct HT as (Hc1 & Hev1 & Hh1 & _).
  set (e1 := cstep P e H0) in *.
  set (h := Z.to_nat (stepm (S P) e1 H1 + Uout (S P))).
  assert (Hhz : Z.of_nat h = (stepm (S P) e1 H1 + Uout (S P))%Z) by (unfold h; lia).
  assert (HG1 : Z.of_nat (H0 - 4) = (UO (S P) t1 s2 + e1)%Z) by (unfold e1, cstep; rewrite HUs; lia).
  destruct (comp_exact_even (S P) s2 e1 l0 (k + 2) h r ltac:(lia) Hs2 ltac:(lia) Hc1 Hev1)
    as (G' & H' & m & HG' & HH' & Hrun2 & Hm).
  assert (EG : G' = H0 - 4) by lia. subst G'.
  assert (EH : H' = H1).
  { pose proof (nextm_Hblank (S P) e1 0 h) as E. rewrite <- HH' in E. unfold stepm in Hhz.
    unfold nextm in E, Hhz. lia. }
  subst H'.
  assert (Em : m = mRe P e H0).
  { unfold mRe, mReZ. unfold Vreg in Hm. rewrite cellsFO in Hm. fold e1.
    assert (EG0 : Z.of_nat G0 = (Uout P + e)%Z) by (unfold Uout, fresh in *; lia).
    lia. }
  subst m. rewrite shed_base_ls in Hrun2.
  pose proof (Hrun l0 2 (H0 - 4) (trainR [H1] r)) as R1.
  replace (Z.to_nat (Uout P + e)) with G0 by (unfold Uout, fresh in *; lia).
  cbn [trainR]. replace H0 with (4 + (H0 - 4)) at 1 by lia.
  eapply progress_trans; [exact R1|]. cbn [trainR] in Hrun2.
  replace (Z.to_nat (Uout (S P) + stepm (S P) e1 H1)) with h by (unfold h; f_equal; lia).
  unfold fresh. exact Hrun2.
Qed.
End lin3m2_reent.

Module lin3m3_reent.
Import lin3t_round lin3k_phi lin3b1_jump lin3d16_comp lin3d25_window lin3d28_climb lin3d32_climb lin3d44_partial lin3m2_reent lin3b2_fast lin3s2_train.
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
Lemma phiONW2_fresh Q : (1 <= Q)%nat ->
  lin3e1b_fastphi2.phiONW2 Q (2 * lin3e0_fastphi.LpF Q - 2) = phiO Q (2 * Lp Q - 2).
Proof.
  intro HQ.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (2 * N.of_nat (Lp Q) - 2)%N with (N.of_nat (2 * Lp Q - 2)) by lia.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO Q t1) (N.of_nat (2 * Lp Q - 2))) as E.
  rewrite phiFN_eq in E. unfold phiF, lin3e1b_fastphi2.phiFNW2 in E. injection E as E. exact E.
Qed.
End lin3m3_reent.

Module lin3m3_child.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d27_death lin3d31_child
 lin3m1_ucert lin3b2_fast List Arith Lia ZArith NArith Bool ListNotations.
Definition stepIncN (st : step) : N := let '(k1, gc, k2, P2, s2) := st in (3 * N.of_nat k2 + 3 * k1)%N.
Definition chainIncN (cs : list step) (fin : step) : N := fold_right (fun st acc => (stepIncN st + acc)%N) (stepIncN fin) cs.
Lemma chainIncN_eq cs fin : N.to_nat (chainIncN cs fin) = chainInc cs fin.
Proof.
  assert (E : forall st, N.to_nat (stepIncN st) = stepInc st)
    by (intros [[[[k1 gc] k2] P2] s2]; unfold stepIncN, stepInc; lia).
  induction cs as [|st cs IH]; [apply E|].
  change (chainIncN (st :: cs) fin) with (stepIncN st + chainIncN cs fin)%N.
  rewrite chainInc_cons, N2Nat.inj_add, E, IH. reflexivity.
Qed.
Definition incOf (cs : list step) (fin : step) (kr : nat) (k1 : N) : N := (chainIncN cs fin + 3 * N.of_nat kr + 3 + 3 * k1)%N.
Lemma incOf_eq cs fin kr k1 : N.to_nat (incOf cs fin kr k1) = (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1)%nat.
Proof. unfold incOf. rewrite <- chainIncN_eq. lia. Qed.
Definition VplN (Pb : nat) : list rt := enc (dg (blkFast Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplN_eq Pb : VplN Pb = Vpl Pb.
Proof.
  unfold VplN, Vpl, WP. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. pose proof (Lp_pos Pb).
  replace (LpN Pb - 1)%N with (N.of_nat (Lp Pb - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Definition cert : Type := (N * nat * nat * nat * N * list step * step)%type.
Definition childChk (P : nat) (rho gbc : N) (ct : cert) : option (nat * N * nat * N * nat) :=
  let '(k1, gc, kr, P0, s0, cs, fin) := ct in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiEN (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
          match chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin with
          | Some (P', s', uf) => Some (P', s', uf, incOf cs fin kr k1, c)
          | None => None
          end
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Theorem childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (Kd P + Z.of_nat uf <= Z.of_nat G2 - Uout P)%Z ->
  Z.of_nat g = (Z.of_nat G2 - Uout P - Kd P - Z.of_nat uf)%Z ->
  cfgR (ls lb K0) n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat gbc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^(c + G2) *> r))
  -[tm]->+ cfgR (ls lb K0) (N.to_nat inc + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  destruct ct as [[[[[[k1 gc] kr] P0] s0] cs] fin]. unfold childChk.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool eqn:Eb; [|discriminate].
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with H1 : Nat.leb 2 P = true, H2 : (k1 <=? rho)%N = true, H3 : (rho <=? _)%N = true,
                  H4 : Nat.leb gc 3 = true, H5 : (_ =? gbc)%N = true |- _ =>
    apply Nat.leb_le in H1; apply N.leb_le in H2; apply N.leb_le in H3; apply Nat.leb_le in H4;
    apply N.eqb_eq in H5; rename H1 into HP, H2 into Hk, H3 into Hr, H4 into Hg, H5 into Hgbc end.
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|] eqn:Ed; try discriminate.
  destruct (rts_eqb Yd _) eqn:EY; [|discriminate]. apply rts_eqb_eq in EY.
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]] eqn:EW; try discriminate.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|]]] [|s K]]|] eqn:Ep; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)) eqn:EF; [|discriminate].
  destruct (iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE)
    as [[[Y [| | | |]] ur]|] eqn:Ei; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool eqn:Eb2; [|discriminate].
  apply andb_prop in Eb2 as [EY2 Hu]. apply rts_eqb_eq in EY2. subst Y. apply N.leb_le in Hu.
  destruct (chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin) as [[[P1 s1] u1]|] eqn:Ec;
    [|discriminate].
  intro H. injection H as <- <- <- <- <-. intros HG Hgz.
  rewrite VplN_eq in Ed. rewrite EY in Ed.
  rewrite lin3m3_reent.phiONW2_fresh in Ed by lia.
  pose proof (child_entry_u P rho k1 gc W s K c0 _ kr ur P0 s0 cs fin P1 s1 u1 lb K0 n G2 g r HP Hk Hr Hg EW Ep EF
                Ed eq_refl Ei ltac:(lia) Ec HG Hgz) as R.
  replace (N.to_nat gbc) with (N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) by lia.
  rewrite incOf_eq.
  exact R.
Qed.
Theorem childChk_cert P rho gbc ct P' s' uf inc c :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  ChildCertU (S P) (N.to_nat rho) (N.to_nat gbc) P' (N.to_nat s') c (Uout P + Kd P + Z.of_nat uf)%Z (N.to_nat inc).
Proof.
  intros Hc lb K0 n G2 g r HU Hg.
  rewrite lin3d31_orbit.phiE_N, lin3d31_orbit.phiO_N.
  exact (childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r Hc ltac:(lia) ltac:(lia)).
Qed.
Definition usedW (F : fam) (s k : N) : N :=
  (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) - N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F s)))%N.
Fixpoint rt2dg (X : list rt) (k : nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb k 0 then Some [] else None
  | Tp :: X' => rt2dg X' (S k)
  | T1 :: X' => option_map (cons (S k)) (rt2dg X' 0)
  | T0 :: X' => if Nat.eqb k 0 then option_map (cons 0%nat) (rt2dg X' 0) else None
  end.
End lin3m3_child.

Module lin3m3_ovf.
Import lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf.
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
End lin3m3_ovf.

Module lin3s4_traing.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_fast.
Lemma usedW_eq F s k : lin3m3_child.usedW F s k = usedFN F s k.
Proof. unfold lin3m3_child.usedW, usedFN, cellsFN, cellsP. rewrite !lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
End lin3s4_traing.

Module lin3s5_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d27_death lin3d31_child lin3b2_fast lin3e0_sim7 lin3m3_child List Arith Lia ZArith
 NArith Bool ListNotations.
Notation phiOW := lin3e1b_fastphi2.phiONW2.
Lemma phiONW2_eq P s : phiOW P s = phiON P s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P tE) s) as E.
  cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. exact E.
Qed.
Fixpoint cellsD (D : list nat) : nat := match D with [] => 0 | d :: D' => d + 3 + cellsD D' end.
Lemma cellsD_eq D : cellsD D = cellsP (D, tE).
Proof.
  unfold cellsP. cbn [tlen tc length fst]. rewrite Nat.add_0_r.
  induction D as [|d D IH]; [reflexivity|]. cbn [cellsD enc]. rewrite rl_app, <- IH.
  destruct d as [|d]; cbn [dt]; [reflexivity|]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
Qed.
Definition usedD (c0 : nat) (k : N) (D : list nat) : N := (3 * k + N.of_nat (cellsD D) - N.of_nat c0)%N.
Lemma usedD_eq P s k : usedD (cellsD (phiOW P s)) k (phiOW P (s - k)) = usedFN (FO P tE) s k.
Proof. unfold usedD, usedFN, cellsFN. rewrite !cellsD_eq. unfold cellsP. cbn [phiFN fst snd]. rewrite !phiONW2_eq. reflexivity. Qed.
Fixpoint rt2dgA (X : list rt) (k : nat) (acc : list nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb k O then Some (List.rev_append acc []) else None
  | Tp :: X' => rt2dgA X' (S k) acc
  | T1 :: X' => rt2dgA X' O (S k :: acc)
  | T0 :: X' => if Nat.eqb k O then rt2dgA X' O (O :: acc) else None
  end.
Definition isCanonO2 (X : list rt) (T : tailT) : option (nat * N * list nat) :=
  match rt2dgA X 0 [] with
  | Some Dl =>
    match decodeW Dl T with
    | Some (FO P0 Tq, s0) =>
      if (tail_eqb Tq T && (s0 <=? 2 * LpN P0)%N)%bool then
        let D := phiOW P0 s0 in if rts_eqb X (enc D) then Some (P0, s0, D) else None
      else None
    | _ => None
    end
  | None => None
  end.
Lemma isCanonO2_spec X T P0 s0 D : isCanonO2 X T = Some (P0, s0, D) -> D = phiOW P0 s0.
Proof.
  unfold isCanonO2. destruct (rt2dgA X 0 []) as [Dl|]; [|discriminate].
  destruct (decodeW Dl T) as [[[a b|a b|a|a] c]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate]. destruct (rts_eqb _ _); [|discriminate].
  intro H. injection H as <- <- <-. reflexivity.
Qed.
Fixpoint canonStride (w fuel : nat) (X : list rt) (T : tailT) (k : nat) : option (nat * nat * N) :=
  match isCanonO2 X T with
  | Some (P0, s0, _) => Some (k, P0, s0)
  | None =>
    match fuel with
    | O => None
    | S f => match iterC w X T with
             | Some (Y, T', _) => canonStride w f Y T' (k + w)
             | None => None
             end
    end
  end.
Definition canonHint (w fc : nat) (X : list rt) (T : tailT) : option (nat * nat * N * list nat) :=
  match isCanonO2 X T with
  | Some (P2, s2, Dd) => Some (0%nat, P2, s2, Dd)
  | None =>
    match canonStride w fc X T 0 with
    | Some (k, P2, s2) => Some (k, P2, s2, phiOW P2 s2)
    | None => None
    end
  end.
Lemma canonHint_spec w fc X T k P2 s2 D2 : canonHint w fc X T = Some (k, P2, s2, D2) -> D2 = phiOW P2 s2.
Proof.
  unfold canonHint. destruct (isCanonO2 X T) as [[[a b] D]|] eqn:E.
  - intro H. injection H as <- <- <- <-. exact (isCanonO2_spec _ _ _ _ _ E).
  - destruct (canonStride w fc X T 0) as [[[a b] c]|]; [|discriminate].
    intro H. injection H as <- <- <- <-. reflexivity.
Qed.
(* Moving k rounds costs 3*k plus the change in the register's length.
   For an even register the fixed part cancels. For an odd one we count
   the full length. The search only proposes an index: the step checker
   reconstructs the digits and checks the exact cost. *)
Local Open Scope N_scope.
Definition jumpCost (size : N -> N) (s k c0 : N) := 3 * k + size (s - k) - c0.
Fixpoint seekJump (fuel : nat) (size : N -> N) (s G c0 lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if hi <=? lo then lo else
    let mid := N.div2 (lo + hi + 1) in
    if jumpCost size s mid c0 <=? G then seekJump f size s G c0 mid hi
    else seekJump f size s G c0 lo (mid - 1)
  end.
Definition jumpWindow (fu P : nat) (size : N -> N) (s G c0 : N) :=
  let hi := N.min s ((G + c0) / 3) in
  (* The variable size is at most 9*P+13 cells. *)
  seekJump fu size s G c0 (hi - (3 * N.of_nat P + 5)) hi.
Definition jumpIndex (fu P : nat) (s G c0 : N) :=
  let size := lin3z09_blkw.cellO P in let k := G / 3 in
  if k <=? s then
    if jumpCost size s k c0 + 2 =? G then k else jumpWindow fu P size s G c0
  else jumpWindow fu P size s G c0.
Local Close Scope N_scope.
Definition stepOK (P : nat) (s G : N) (c0 : nat) (k1 : N) (Dk : list nat) (gc : nat) : bool :=
  ((k1 <=? s) && (s <=? 2 * LpN P) && (usedD c0 k1 Dk + N.of_nat gc =? G))%N.
Lemma stepOK_b P s G k1 gc :
  stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1)) gc = true ->
  ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N = true.
Proof. unfold stepOK. rewrite usedD_eq. exact (fun h => h). Qed.
Lemma lin3s5_rts_refl X : rts_eqb X X = true.
Proof. induction X as [|[] X IH]; cbn [rts_eqb rt_eqb andb]; try reflexivity; exact IH. Qed.
Definition entryWord (P : nat) := enc (dg (lin3e1b_fastphi2.blkW2 P (lin3e0_fastphi.LpF P - 1)) ++ [0%nat]).
Lemma entryWord_eq P : entryWord P = VplN P.
Proof. unfold entryWord, VplN. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Definition childChkHead (P : nat) (rho gbc : N) (hd : N * nat * nat * nat * N) : option (N * nat) :=
  let '(k1, gc, kr, P0, s0) := hd in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedW (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match dsweep (entryWord (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (lin3e1b_fastphi2.phiENW2 (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiOW P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
            Some ((6 * LpN P - N.of_nat ur)%N, c)
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Lemma evenHead P s : lin3e1b_fastphi2.phiENW2 P s = phiEN P s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE P tE) s) as E.
  exact (f_equal (@fst _ _) E).
Qed.
Lemma childChk_split P rho gbc k1 gc kr P0 s0 cs fin r :
  match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
  | Some (G0, c) =>
    match chainb P0 s0 G0 (gapsN (P - 1) ++ [6%N]) cs fin with
    | Some (P', s', uf) => Some (P', s', uf, incOf cs fin kr k1, c)
    | None => None
    end
  | None => None
  end = Some r ->
  childChk P rho gbc (k1, gc, kr, P0, s0, cs, fin) = Some r.
Proof.
  unfold childChkHead, childChk. rewrite entryWord_eq, evenHead, (phiONW2_eq P0 s0).
  rewrite lin3s4_traing.usedW_eq.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool; [|discriminate].
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c]|]; try discriminate.
  destruct (rts_eqb Yd _); [|discriminate].
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]]; try discriminate.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|]]] [|s K]]|]; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)); [|discriminate].
  destruct (iterC kr _ tE) as [[[Y [| | | |]] ur]|]; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool; [|discriminate].
  exact (fun h => h).
Qed.
Definition genHead (fs : nat) (P : nat) (rho gbc : N) : option (N * nat * nat * nat * N) :=
  let size := lin3z09_blkw.cellY (S P) in let c0 := size rho in
  let k1 := jumpWindow 64 (S P) size rho gbc c0 in
  let gcN := (gbc - jumpCost size rho k1 c0)%N in
  if (gcN <=? 3)%N then
  let gc := N.to_nat gcN in
  match enc (lin3e1b_fastphi2.phiENW2 (S P) (rho - k1)) with
  | Tp :: T1 :: W =>
    match lin3s_frame.psweep [3] W with
    | Some (2 :: s :: K) =>
      match canonStride 16 fs (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE 0 with
      | Some (kr, P0, s0) => Some (k1, gc, kr, P0, s0)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.
Definition fuS : nat := 4000.
Definition fuU : nat := 64.
Definition fuC : nat := 5000.
End lin3s5_child.

Module lin3s7_cells.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
Local Open Scope N_scope.
Definition sOf (xm : bool) (LP rho : N) : N := if xm then rho + 1 else rho + LP + 1.
Definition xd (xm : bool) : nat := if xm then 1%nat else 0%nat.
Lemma phiON_sOf P xm rho : rho < LpN P ->
  phiON P (sOf xm (LpN P) rho) = (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intro H. pose proof (LpN_pos P). unfold phiON, sOf, xd. rewrite !blkFast_eq.
  destruct xm.
  - destruct (N.eqb_spec (rho + 1) 0); [lia|]. destruct (N.leb_spec (rho + 1) (LpN P)); [|lia].
    replace (rho + 1 - 1) with rho by lia. reflexivity.
  - destruct (N.eqb_spec (rho + LpN P + 1) 0); [lia|].
    destruct (N.leb_spec (rho + LpN P + 1) (LpN P)); [lia|].
    replace (rho + LpN P + 1 - LpN P - 1) with rho by lia. reflexivity.
Qed.
Lemma cellsD_app A B : lin3s5_child.cellsD (A ++ B) = (lin3s5_child.cellsD A + lin3s5_child.cellsD B)%nat.
Proof. induction A as [|d A IH]; cbn [app lin3s5_child.cellsD]; lia. Qed.
Lemma cellsD_dg w : N.of_nat (lin3s5_child.cellsD (dg w)) = 6 * N.of_nat (length w) + cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg length cellsW]. rewrite cellsD_app, Nat2N.inj_add, IH.
  rewrite Nat2N.inj_succ. destruct x; cbn [pdig lin3s5_child.cellsD ccl]; lia.
Qed.
Lemma cellsFN_O P s : cellsFN (FO P tE) s = lin3s5_child.cellsD (phiON P s).
Proof. rewrite lin3s5_child.cellsD_eq. reflexivity. Qed.
Theorem cellsO_blk P xm rho : rho < LpN P ->
  N.of_nat (cellsFN (FO P tE) (sOf xm (LpN P) rho)) = 11 + N.of_nat (xd xm) + 6 * N.of_nat P + cellsW (blkN P rho).
Proof.
  intro H. rewrite cellsFN_O, phiON_sOf by exact H.
  change (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat with ([2; xd xm] ++ dg (blkN P rho) ++ [0])%nat.
  rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length. cbn [lin3s5_child.cellsD]. lia.
Qed.
(* The position and the number of cells both have a fixed contribution
   from the prefix. It cancels in a move inside the block. *)
Definition famS (F : fam) : fam :=
  match F with FO P T => FO (S P) T | FE P T => FE (S P) T | FVE P => FVE (S P) | FVO P => FVO (S P) end.
Definition vOf (F : fam) (xm : bool) (LP rho : N) : N :=
  match F with FO _ _ => sOf xm LP rho | _ => rho end.
Definition preD (F : fam) (xm : bool) : list nat := match F with FO _ _ => [2; xd xm]%nat | _ => [2%nat] end.
Lemma preD_S F xm : preD (famS F) xm = preD F xm.
Proof. destruct F; reflexivity. Qed.
Lemma vOf_sub F xm L rho d : d <= rho -> vOf F xm L (rho - d) = vOf F xm L rho - d.
Proof. intro H. destruct F; cbn [vOf]; try reflexivity. unfold sOf; destruct xm; lia. Qed.
Lemma vOf_ge F xm L rho : rho <= vOf F xm L rho.
Proof. destruct F; cbn [vOf]; try lia. unfold sOf; destruct xm; lia. Qed.
Lemma vOf_max F P T xm rho : F = FO P T \/ F = FE P T -> rho < LpN P ->
  vOf F xm (LpN P) rho <= maxSN F.
Proof. intros [-> | ->] H; cbn [vOf maxSN]; [unfold sOf; destruct xm|]; lia. Qed.
Lemma block_digits F P T xm rho : F = FO P T \/ F = FE P T -> rho < LpN P ->
  phiFN F (vOf F xm (LpN P) rho) = (preD F xm ++ dg (blkN P rho) ++ [0%nat], T).
Proof.
  intros [-> | ->] Hr; cbn [phiFN vOf preD].
  - rewrite phiON_sOf by exact Hr. reflexivity.
  - unfold phiEN. rewrite blkFast_eq. reflexivity.
Qed.
Lemma rl_enc_cellsD D : rl (enc D) = lin3s5_child.cellsD D.
Proof. rewrite lin3s5_child.cellsD_eq. unfold lin3b2_fast.cellsP. cbn [tlen tc length fst snd]. lia. Qed.
Lemma block_cells F P T xm rho : F = FO P T \/ F = FE P T -> rho < LpN P ->
  N.of_nat (cellsFN F (vOf F xm (LpN P) rho)) =
  N.of_nat (lin3s5_child.cellsD (preD F xm)) + 6 * N.of_nat P + 3 + N.of_nat (tlen T) + cellsW (blkN P rho).
Proof.
  intros HF Hr. unfold cellsFN. rewrite (block_digits _ _ _ _ _ HF Hr). cbn [fst snd].
  rewrite rl_enc_cellsD, !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length.
  cbn [lin3s5_child.cellsD]. lia.
Qed.
Fixpoint nfrz (w : list ps) : N := match w with [] => 0 | x :: v => (if nfz x then 0 else 1) + nfrz v end.
Lemma cellsW_sD w : cellsW w + 2 * N.of_nat (length w) = sD w + 4 * nfrz w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [cellsW sD nfrz length]. rewrite Nat2N.inj_succ.
  destruct x; cbn [ccl dlt nfz]; lia.
Qed.
End lin3s7_cells.

Module lin3s5_absorb.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_fast.
Definition usedP (F : fam) (s k : N) (c0 : nat) : N :=
  (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) - N.of_nat c0)%N.
Definition fuL : nat := 100000.
Definition cellsQ (PS : list nat * tailT) : nat := (lin3s5_child.cellsD (fst PS) + tlen (snd PS))%nat.
Lemma cellsQ_eq PS : cellsQ PS = cellsP PS.
Proof.
  destruct PS as [D T]. unfold cellsQ, cellsP. cbn [fst snd].
  pose proof (lin3s5_child.cellsD_eq D) as E. unfold cellsP in E. cbn [fst snd tlen tc length] in E.
  rewrite E. lia.
Qed.
End lin3s5_absorb.
