From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d9_t1 lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_noexit lin3d25_comp lin3d25_train lin3d26_debris lin3d44_partial lin3c5_res lin3d26_walk lin3d27_death lin3d40_hp.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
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
Lemma UO_mono P s s' : s <= s' -> s' <= 2 * Lp P -> (UO P t1 s <= UO P t1 s')%Z.
Proof.
  intros H. induction H as [|s' H IH]; intro Hs; [lia|].
  destruct (UO_step P t1 (S s') (or_intror eq_refl) ltac:(lia)) as (c & E & Hc & _).
  replace (S s' - 1) with s' in E by lia. specialize (IH ltac:(lia)). lia.
Qed.
Lemma contact_unique P s s' (u : Z) : 1 <= s <= 2 * Lp P -> 1 <= s' <= 2 * Lp P ->
  UO P t1 s = u -> UO P t1 (s - 1) = (u - 4)%Z -> UO P t1 s' = u -> UO P t1 (s' - 1) = (u - 4)%Z -> s = s'.
Proof.
  intros Hs Hs' H1 H2 H3 H4. destruct (Nat.lt_trichotomy s s') as [Hl|[E|Hl]]; [|exact E|].
  - pose proof (UO_mono P s (s' - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (UO_mono P s' (s - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Definition c1w (w : list ps) : bool :=
  (2 <=? length w) && forallb (fun y => negb (bd y)) (removelast w).
Lemma c1w_split w : c1w w = true ->
  exists w0 y1 y2, w = w0 ++ [y1; y2] /\ Forall (fun y => bd y = false) (w0 ++ [y1]).
Proof.
  unfold c1w. intro H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1.
  destruct (rev w) as [|y2 [|y1 w0r]] eqn:E.
  - apply (f_equal (@rev ps)) in E. rewrite rev_involutive in E. subst w. cbn in H1. lia.
  - apply (f_equal (@rev ps)) in E. rewrite rev_involutive in E. subst w. cbn in H1. lia.
  - apply (f_equal (@rev ps)) in E. rewrite rev_involutive in E. cbn [rev] in E.
    exists (rev w0r), y1, y2. split; [rewrite E, <- app_assoc; reflexivity|].
    rewrite E in H2. replace ((rev w0r ++ [y1]) ++ [y2]) with ((rev w0r ++ [y1]) ++ [y2]) in H2 by reflexivity.
    rewrite removelast_last in H2. apply Forall_forall. intros x Hx. rewrite forallb_forall in H2.
    specialize (H2 x Hx). destruct (bd x); [discriminate | reflexivity].
Qed.
Theorem c1w_sound P s' : 1 <= s' <= Lp P -> c1w (blk P (s' - 1)) = true -> C1at (phiO P s').
Proof.
  intros Hs Hc. destruct (c1w_split _ Hc) as (w0 & y1 & y2 & E & HF).
  unfold phiO. replace (s' =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (s' <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  exists 1, w0, y1, y2. split; [rewrite E; reflexivity|]. split; [lia | exact HF].
Qed.
Theorem comp_g1_x P (e : Z) s G H h l0 r : 2 <= P -> (e <= - Tthr P)%Z -> (e mod 4 = 1)%Z ->
  1 <= s <= 2 * Lp P -> UO P t1 s = (1 - e)%Z -> UO P t1 (s - 1) = (- 3 - e)%Z -> C1at (phiO P (s - 1)) ->
  Z.of_nat G = (Uout P + e)%Z -> Z.of_nat H = Hblank P e 1 h ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + Z.to_nat (mE P e + 24)]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hc Hm4 Hs HU1 HU0 HC1 HG HH. pose proof (Lp_ge5 P ltac:(lia)) as HL.
  assert (Hneg : (e < 0)%Z) by (unfold Tthr, lin3d14_kappa.e in Hc; lia).
  assert (Hs0 : fresh P <= 2 * Lp P) by (unfold fresh; lia).
  destruct (first_contact P t1 (fresh P) e (or_intror eq_refl) Hs0 Hneg ltac:(unfold Uout, fresh in *; lia))
    as (s' & Hs' & Hg & HU1' & HR).
  destruct (Ul_phiO_mod4 P t1 s' (or_intror eq_refl) ltac:(unfold fresh in *; lia)) as [k Hk].
  assert (HUs' : UO P t1 s' = (1 - e)%Z).
  { assert (E4 : ((UO P t1 s' + e) mod 4 = 1)%Z).
    { rewrite Hk. rewrite Z.add_comm, <- Z.add_mod_idemp_r by lia.
      replace (4 * Z.of_nat k mod 4)%Z with 0%Z by (rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity).
      rewrite Z.add_0_r. exact Hm4. }
    assert (E1 : (UO P t1 s' + e = 1)%Z).
    { rewrite Z.mod_small in E4 by lia. exact E4. }
    lia. }
  assert (Es : s' = s).
  { apply (contact_unique P s' s (1 - e)); try lia; unfold fresh in *; lia. }
  subst s'.
  assert (HT : (Tthr P + 1 <= UO P t1 s)%Z) by lia.
  assert (Hused : Z.of_nat (usedF (FO P t1) (fresh P) (fresh P - s)) = (UO P t1 (fresh P) - UO P t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (fresh P - (fresh P - s)) with s by lia; reflexivity).
  destruct (gap1_C1_reentry P s HP ltac:(lia) HT HR HC1) as (E & a & N & s2 & u & Ha & HE & _ & Hs2 & HI).
  pose proof (lin3d9_t1.t1_g1_out (enc (phiO P s)) _ E a HR ltac:(rewrite HE; reflexivity) Ha) as HM.
  destruct (comp_law_exact P s 1 l0 (3 * (fresh P - s) + 2) _ N s2 u h r ltac:(lia) ltac:(lia) ltac:(lia) HR
              ltac:(exact HM) HI ltac:(lia)) as (H' & HH' & Hrun & Hlaw).
  assert (HV := Vreg_jump P 2 (fresh P) s ltac:(lia) Hs0).
  assert (Hm : Z.of_nat (3 + (3 * s2 + (3 * N + (3 + (3 * (fresh P - s) + 2))))) = (mE P e + 24)%Z).
  { pose proof (kap_eq P ltac:(lia)) as K.
    assert (Hd : (M1pos P (3 * (fresh P - s) + 2) s 1 - Vreg P (3 * (fresh P - s) + 2) s = 1 - UO P t1 s)%Z)
      by (unfold M1pos, Vreg; lia).
    rewrite Hd, HV in Hlaw. unfold fresh in Hlaw |- *. change (gterm 1) with 24%Z in Hlaw. unfold mE.
    revert Hlaw K HU1. generalize (Vreg P 2 (2 * Lp P - 2)) (Fc P) (cA P) (UO P t1 s) (2 ^ muZ P)%Z.
    intros V F A U M Hlaw K HU. lia. }
  assert (EG : G = usedF (FO P t1) (fresh P) (fresh P - s) + 1) by (unfold Uout, fresh in HG, Hused |- *; lia). subst G.
  assert (EH : H' = H) by (rewrite HU1 in HH'; replace (Z.of_nat 1 - (1 - e))%Z with e in HH' by lia; lia).
  subst H'.
  replace (3 + Z.to_nat (mE P e + 24)) with (3 + (3 + (3 * s2 + (3 * N + (3 + (3 * (fresh P - s) + 2)))))) by lia.
  rewrite <- shed_base_ls. apply jump_then; [lia | lia | exact Hrun].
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
