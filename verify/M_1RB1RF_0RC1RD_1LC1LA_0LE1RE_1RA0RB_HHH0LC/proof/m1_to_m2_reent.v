(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Streams.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb d28_to_d44_partial.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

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
End lin3m2_ahalf.

Module lin3m1_frame.
Import lin3r_round lin3t_round lin3b1_jump lin3b2_sim Streams.
Definition rd (t : tape) (z : Z) : Sym :=
  match t with (l, s, r) =>
    if Z.ltb 0 z then Str_nth (Z.to_nat (z - 1)) r
    else if Z.ltb z 0 then Str_nth (Z.to_nat (- z - 1)) l else s end.
Lemma Str_nth_S {A} n (a : A) s : Str_nth (S n) (Cons a s) = Str_nth n s.
Proof. reflexivity. Qed.
Lemma Str_nth_tl_S {A} n (s : Stream A) : Str_nth (S n) s = Str_nth n (tl s).
Proof. destruct s. reflexivity. Qed.
Lemma rd_step tm c c' : c -[tm]-> c' ->
  exists d, (d = 1 \/ d = -1)%Z /\ forall z, z <> 0%Z -> rd (snd c') (z - d) = rd (snd c) z.
Proof.
  intro H. destruct H as [q q' s s' l r Ht | q q' s s' l r Ht].
  - exists (-1)%Z. split; [right; reflexivity|]. intros z Hz. cbn [snd move_left rd].
    destruct (Z.ltb_spec 0 z) as [H1|H1].
    + rewrite (proj2 (Z.ltb_lt 0 (z - -1))) by lia.
      replace (Z.to_nat (z - -1 - 1)) with (S (Z.to_nat (z - 1))) by lia. apply Str_nth_S.
    + destruct (Z.ltb_spec z 0) as [H2|H2]; [|lia].
      destruct (Z.eq_dec z (-1)) as [->|E].
      * cbn. reflexivity.
      * rewrite (proj2 (Z.ltb_ge 0 (z - -1))) by lia. rewrite (proj2 (Z.ltb_lt (z - -1) 0)) by lia.
        replace (Z.to_nat (- z - 1)) with (S (Z.to_nat (- (z - -1) - 1))) by lia.
        rewrite Str_nth_tl_S. reflexivity.
  - exists 1%Z. split; [left; reflexivity|]. intros z Hz. cbn [snd move_right rd].
    destruct (Z.ltb_spec 0 z) as [H1|H1].
    + destruct (Z.eq_dec z 1) as [->|E].
      * cbn. reflexivity.
      * rewrite (proj2 (Z.ltb_lt 0 (z - 1))) by lia.
        replace (Z.to_nat (z - 1)) with (S (Z.to_nat (z - 1 - 1))) by lia.
        rewrite Str_nth_tl_S. reflexivity.
    + destruct (Z.ltb_spec z 0) as [H2|H2]; [|lia].
      rewrite (proj2 (Z.ltb_ge 0 (z - 1))) by lia. rewrite (proj2 (Z.ltb_lt (z - 1) 0)) by lia.
      replace (Z.to_nat (- (z - 1) - 1)) with (S (Z.to_nat (- z - 1))) by lia. apply Str_nth_S.
Qed.
Lemma rd_far tm n c c' : c -[tm]->> n / c' ->
  exists D, (Z.abs D <= Z.of_nat n)%Z /\
    forall z, (Z.of_nat n <= Z.abs z)%Z -> rd (snd c') (z - D) = rd (snd c) z.
Proof.
  induction 1 as [c | n c c1 c' Hs Hm IH].
  - exists 0%Z. split; [lia|]. intros z _. f_equal. lia.
  - destruct (rd_step _ _ _ Hs) as (d & Hd & Hstep). destruct IH as (D & HD & Hfar).
    exists (d + D)%Z. split; [lia|]. intros z Hz.
    replace (z - (d + D))%Z with ((z - d) - D)%Z by lia.
    rewrite Hfar by lia. apply Hstep. lia.
Qed.
Definition aper (s : side) : Prop :=
  forall k J, 0 < k -> exists j, J <= j /\ Str_nth j s <> Str_nth (j + k) s.
Lemma per_zero s (kz : Z) J : aper s ->
  (forall j, J <= j -> (0 <= Z.of_nat j + kz)%Z -> Str_nth j s = Str_nth (Z.to_nat (Z.of_nat j + kz)) s) ->
  kz = 0%Z.
Proof.
  intros Ha H. destruct (Z.lt_trichotomy kz 0) as [Hn|[E|Hp]]; [|exact E|].
  - exfalso. set (k := Z.to_nat (- kz)).
    destruct (Ha k (J + k) ltac:(unfold k; lia)) as (j & Hj & Hne). apply Hne.
    rewrite (H (j + k)) by (unfold k in *; lia). f_equal. unfold k in *. lia.
  - exfalso. set (k := Z.to_nat kz).
    destruct (Ha k J ltac:(unfold k; lia)) as (j & Hj & Hne). apply Hne.
    rewrite (H j) by lia. f_equal. unfold k. lia.
Qed.
Lemma Str_nth_app (A : list Sym) (s : side) i : length A <= i -> Str_nth i (A *> s) = Str_nth (i - length A) s.
Proof.
  revert i. induction A as [|a A IH]; intros i Hi.
  - cbn. rewrite Nat.sub_0_r. reflexivity.
  - destruct i as [|i]; [cbn in Hi; lia|]. cbn [Str_app]. rewrite Str_nth_S. cbn [length] in Hi |- *.
    apply IH. lia.
Qed.
Theorem frame_rigid_n tm n q q' (A B A' B' : list Sym) h h' l r : aper l -> aper r ->
  (q, (A *> l, h, B *> r)) -[tm]->> n / (q', (A' *> l, h', B' *> r)) ->
  length A + length B = length A' + length B'.
Proof.
  intros Hl Hr Hrun. destruct (rd_far _ _ _ _ Hrun) as (D & HD & Hfar). cbn [snd] in Hfar.
  assert (ER : (Z.of_nat (length B) - D - Z.of_nat (length B') = 0)%Z).
  { apply (per_zero r _ n Hr). intros j Hj Hk.
    pose proof (Hfar (Z.of_nat (j + 1 + length B)) ltac:(lia)) as E. cbn [rd] in E.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (j + 1 + length B)))) in E by lia.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (j + 1 + length B) - D))) in E by lia.
    rewrite !Str_nth_app in E by lia.
    replace (Z.to_nat (Z.of_nat (j + 1 + length B) - 1) - length B) with j in E by lia.
    rewrite <- E. f_equal. lia. }
  assert (EL : (Z.of_nat (length A) + D - Z.of_nat (length A') = 0)%Z).
  { apply (per_zero l _ n Hl). intros j Hj Hk.
    pose proof (Hfar (- Z.of_nat (j + 1 + length A))%Z ltac:(lia)) as E. cbn [rd] in E.
    rewrite (proj2 (Z.ltb_ge 0 (- Z.of_nat (j + 1 + length A))%Z)) in E by lia.
    rewrite (proj2 (Z.ltb_lt (- Z.of_nat (j + 1 + length A))%Z 0)) in E by lia.
    rewrite (proj2 (Z.ltb_ge 0 (- Z.of_nat (j + 1 + length A) - D)%Z)) in E by lia.
    rewrite (proj2 (Z.ltb_lt (- Z.of_nat (j + 1 + length A) - D)%Z 0)) in E by lia.
    rewrite !Str_nth_app in E by lia.
    replace (Z.to_nat (- - Z.of_nat (j + 1 + length A) - 1) - length A) with j in E by lia.
    rewrite <- E. f_equal. lia. }
  lia.
Qed.
Theorem frame_rigid tm q q' (A B A' B' : list Sym) h h' l r : aper l -> aper r ->
  (q, (A *> l, h, B *> r)) -[tm]->* (q', (A' *> l, h', B' *> r)) ->
  length A + length B = length A' + length B'.
Proof.
  intros Hl Hr H. destruct (with_counter H) as [n Hn]. exact (frame_rigid_n tm n _ _ _ _ _ _ _ _ _ _ Hl Hr Hn).
Qed.
Definition ispow2 (i : nat) : bool := Nat.eqb i (2 ^ Nat.log2 i).
Definition apf (i : nat) : Sym := if ispow2 i then S1 else S0.
CoFixpoint apFrom (i : nat) : side := Cons (apf i) (apFrom (S i)).
Definition apS : side := apFrom 1.
Lemma apFrom_nth j : forall i, Str_nth j (apFrom i) = apf (i + j).
Proof.
  induction j as [|j IH]; intro i.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Str_nth_tl_S. change (tl (apFrom i)) with (apFrom (S i)). rewrite IH. f_equal. lia.
Qed.
Lemma ispow2_pow m : ispow2 (2 ^ m) = true.
Proof. unfold ispow2. rewrite Nat.log2_pow2 by lia. apply Nat.eqb_refl. Qed.
Lemma ispow2_between m x : 2 ^ m < x < 2 ^ S m -> ispow2 x = false.
Proof.
  intro H. unfold ispow2. rewrite (Nat.log2_unique x m) by (cbn [Nat.pow] in *; lia).
  apply Nat.eqb_neq. lia.
Qed.
Lemma pow2_ge m : m < 2 ^ m.
Proof. induction m as [|m IH]; cbn [Nat.pow]; lia. Qed.
Theorem aper_apS : aper apS.
Proof.
  intros k J Hk. set (m := J + k). exists (2 ^ m - 1). pose proof (pow2_ge m) as Hm.
  assert (Hpk : 2 ^ m < 2 ^ m + k < 2 ^ S m) by (cbn [Nat.pow]; unfold m in *; lia).
  split; [unfold m in *; lia|].
  unfold apS. rewrite !apFrom_nth. unfold apf.
  replace (1 + (2 ^ m - 1)) with (2 ^ m) by lia. rewrite ispow2_pow.
  replace (1 + (2 ^ m - 1 + k)) with (2 ^ m + k) by lia. rewrite (ispow2_between m) by exact Hpk.
  discriminate.
Qed.
Theorem uniform_width tm q q' (A B A' B' : list Sym) h h' :
  (forall l r, (q, (A *> l, h, B *> r)) -[tm]->* (q', (A' *> l, h', B' *> r))) ->
  length A + length B = length A' + length B'.
Proof. intro H. apply (frame_rigid tm q q' A B A' B' h h' apS apS aper_apS aper_apS (H apS apS)). Qed.
Fixpoint lsw (K : list nat) : list Sym := match K with [] => [] | t :: K' => [S0] ++ [S1]^^t ++ lsw K' end.
Fixpoint Lc (K : list nat) : nat := match K with [] => 0 | t :: K' => S (t + Lc K') end.
Lemma lpow_len1 (n : nat) : length ([S1]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma lpow_len0 (n : nat) : length ([S0]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma ls_lsw l K : ls l K = lsw K *> l.
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [ls lsw]. rewrite !Str_app_assoc, IH. reflexivity. Qed.
Lemma len_lsw K : length (lsw K) = Lc K.
Proof.
  induction K as [|t K IH]; [reflexivity|].
  cbn [lsw Lc]. rewrite <- IH. cbn [app length]. rewrite length_app, lpow_len1. reflexivity.
Qed.
Lemma cfgR_ls l0 K n X w r :
  cfgR (ls l0 K) n X (w *> r) = (C, ((([S0;S0] ++ [S1]^^n) ++ lsw K) *> l0, S1, ([S0] ++ flat X ++ w) *> r)).
Proof.
  rewrite cfgR_eq. unfold base. rewrite ls_lsw. rewrite !Str_app_assoc. reflexivity.
Qed.
Theorem cfgR_width tm K K' n n' X X' (w w' : list Sym) :
  (forall l0 r, cfgR (ls l0 K) n X (w *> r) -[tm]->* cfgR (ls l0 K') n' X' (w' *> r)) ->
  Lc K + n + length (flat X) + length w = Lc K' + n' + length (flat X') + length w'.
Proof.
  intro H.
  assert (H' : forall l r, (C, ((([S0;S0] ++ [S1]^^n) ++ lsw K) *> l, S1, ([S0] ++ flat X ++ w) *> r)) -[tm]->*
                           (C, ((([S0;S0] ++ [S1]^^n') ++ lsw K') *> l, S1, ([S0] ++ flat X' ++ w') *> r))).
  { intros l r. rewrite <- !cfgR_ls. apply H. }
  pose proof (uniform_width tm C C _ _ _ _ S1 S1 H') as E.
  rewrite !length_app, !lpow_len1, !len_lsw in E. cbn [length] in E. lia.
Qed.
Theorem cfgR_width_p tm K K' n n' X X' (w w' : list Sym) :
  (forall l0 r, cfgR (ls l0 K) n X (w *> r) -[tm]->+ cfgR (ls l0 K') n' X' (w' *> r)) ->
  Lc K + n + length (flat X) + length w = Lc K' + n' + length (flat X') + length w'.
Proof. intro H. apply cfgR_width with tm. intros l0 r. apply progress_evstep, H. Qed.
End lin3m1_frame.

Module lin3m1_uchild.
Import lin3r_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_lock lin3d25_train
 lin3d28_climb lin3d28_dd lin3d28_aend.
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
Theorem climb_casc_u Hs : forall P s0 (e : Z), 1 <= P -> s0 <= 2 * Lp P -> (0 <= UO P t1 s0 + e)%Z ->
  ClimbOK P e Hs ->
  exists s1 k G1, s1 <= 2 * Lp (length Hs + P) /\
    Z.of_nat G1 = (UO (length Hs + P) t1 s1 + clast P e Hs)%Z /\
    forall l0 n G r, Z.of_nat G = (UO P t1 s0 + e)%Z ->
      cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> trainR Hs r) -[tm]->*
      cfgR l0 (k + n) (enc (phiO (length Hs + P) s1)) (tc t1 *> [S0]^^G1 *> r).
Proof.
  induction Hs as [|H Hs IH]; intros P s0 e HP Hs0 HG HOK.
  - set (G := Z.to_nat (UO P t1 s0 + e)).
    exists s0, 0, G. cbn [length Nat.add clast]. split; [exact Hs0|]. split; [unfold G; lia|].
    intros l0 n G' r HG'. assert (E : G' = G) by (unfold G; lia). subst G'. apply evstep_refl.
  - destruct HOK as (Hneg & Hev & HC & HH & HOK).
    destruct (climb_canon_u P s0 e HP Hs0 HG Hneg Hev HC) as (G0 & s2 & k0 & HG0 & Hs2 & HU & Hrun).
    destruct (IH (S P) s2 (cstep P e H) ltac:(lia) Hs2 ltac:(unfold cstep; rewrite HU; lia) HOK)
      as (s1 & k1 & G1 & Hs1 & HG1 & Hrun2).
    replace (length Hs + S P) with (length (H :: Hs) + P) in * by (cbn; lia).
    exists s1, (k1 + k0), G1. split; [exact Hs1|]. split; [exact HG1|].
    intros l0 n G r HG'. assert (EG : G = G0) by lia. subst G.
    cbn [trainR]. replace H with (4 + (H - 4)) at 1 by lia.
    eapply evstep_trans; [apply progress_evstep; apply Hrun|].
    replace (k1 + k0 + n) with (k1 + (k0 + n)) by lia.
    apply Hrun2. unfold cstep. lia.
Qed.
Theorem aend_top_u Pt s1 (e : Z) Pb rho k u : s1 <= 2 * Lp Pt -> (0 <= UO Pt t1 s1 + e)%Z ->
  (e < 0)%Z -> (e mod 4 = 2)%Z -> DDOK Pt e Pb rho k u ->
  exists kA, forall l0 n G g r, Z.of_nat G = (UO Pt t1 s1 + e)%Z ->
    cfgR l0 n (enc (phiO Pt s1)) (tc t1 *> [S0]^^G *> Dd *> [S0]^^(4 + u + g) *> r) -[tm]->+
    cfgR l0 (kA + n) (enc (phiE Pb rho)) (tc tE *> [S0]^^g *> r).
Proof.
  intros Hs1 HG Hneg Hm HD.
  destruct (first_contact Pt t1 s1 e (or_intror eq_refl) Hs1 Hneg HG) as (s & Hs & Hg & HU1 & HR).
  destruct (Ul_phiO_mod4 Pt t1 s (or_intror eq_refl) ltac:(lia)) as [j Hj].
  assert (Hg2 : (UO Pt t1 s + e = 2)%Z) by (unfold UO in *; lia).
  destruct (HD s ltac:(lia) ltac:(lia) HR) as (Y & HY & HI).
  assert (Hused : Z.of_nat (usedF (FO Pt t1) s1 (s1 - s)) = (UO Pt t1 s1 - UO Pt t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s1 - (s1 - s)) with s by lia; reflexivity).
  exists (3 * k + (3 + 3 * (s1 - s))). intros l0 n G g r HG'.
  assert (EG : G = usedF (FO Pt t1) s1 (s1 - s) + 2) by lia. subst G.
  destruct (iterC_steps k Y tE _ _ u l0 (3 + (3 * (s1 - s) + n)) g r HI) as [t [_ Ht]].
  replace (3 * k + (3 + 3 * (s1 - s)) + n) with (3 * k + (3 + (3 * (s1 - s) + n))) by lia.
  apply jump_then; [lia | lia |].
  eapply progress_evstep_trans.
  - change ([S0]^^2 *> Dd *> [S0]^^(4 + u + g) *> r) with ([S0;S0] *> Dd *> [S0;S0;S0;S0] *> [S0]^^(u + g) *> r).
    apply (dd_sound _ _ l0 (3 * (s1 - s) + n) ([S0]^^(u + g) *> r) HY).
  - exact (without_counter _ _ _ _ Ht).
Qed.
End lin3m1_uchild.

Module lin3m2_child.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d28_climb lin3d28_dd lin3d28_aend lin3d44_partial.
Local Open Scope nat_scope.
Theorem aend_u P (e : Z) Hc Pb rho k u : 1 <= P -> (0 <= Uout P + e)%Z -> ClimbOK P e Hc ->
  (clast P e Hc < 0)%Z -> (clast P e Hc mod 4 = 2)%Z -> DDOK (length Hc + P) (clast P e Hc) Pb rho k u ->
  exists nB, forall l K g r,
    cfgR (ls l K) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR Hc (Dd *> [S0]^^(4 + u + g) *> r))
      -[tm]->+ cfgR (ls l K) nB (enc (phiE Pb rho)) (tc tE *> [S0]^^g *> r).
Proof.
  intros HP HU HOK Hneg Hm HD.
  destruct (lin3m1_uchild.climb_casc_u Hc P (fresh P) e HP ltac:(unfold fresh; lia) ltac:(unfold Uout, fresh in *; lia) HOK)
    as (s1 & kC & G1 & Hs1 & HG1 & R1).
  destruct (lin3m1_uchild.aend_top_u (length Hc + P) s1 (clast P e Hc) Pb rho k u Hs1 ltac:(lia) Hneg Hm HD)
    as (kA & R2).
  exists (kA + (kC + 2)). intros l K g r.
  pose proof (R1 (ls l K) 2 (Z.to_nat (Uout P + e)) (Dd *> [S0]^^(4 + u + g) *> r) ltac:(unfold Uout, fresh in *; lia)) as R1'.
  eapply evstep_progress_trans; [exact R1'|]. exact (R2 (ls l K) (kC + 2) G1 g r HG1).
Qed.
End lin3m2_child.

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
