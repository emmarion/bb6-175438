From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_cells lin3w_wipe.
From Coq Require Import List Arith Lia.
Import ListNotations.
Lemma zeros_snoc' m (x : side) : [0]^^m *> 0 >> x = 0 >> [0]^^m *> x.
Proof. apply zeros_snoc. Qed.
Lemma rs_rep_nil m r : rs (repeat Tp m) r = [0]^^m *> r.
Proof. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem ovf_pp_wipe l K n Y' r :
  cfgr (ls l K) n (Tp :: Tp :: T1 :: Y') r -[tm]->+ CHr l K (repeat Tp (S n)) ([1;1;1;1;1;1;1] *> rs Y' r).
Proof.
  unfold cfgr, CHr, base. cbn [ls rs rc].
  eapply progress_evstep_trans.
  - apply (c_ovf_pp ([1]^^n *> ls l K) ([1;1;1] *> rs Y' r)).
  - change ([1] *> [1]^^n *> ls l K) with (ls l K <* [1]^^(S n)).
    eapply evstep_trans.
    + apply (wipe_ev (S n) (ls l K) ([0;1;1;1;1] *> [1;1;1] *> rs Y' r)).
    + rewrite rs_rep_nil.
      replace ([1] *> [0]^^(S n) *> [0;1;1;1;1] *> [1;1;1] *> rs Y' r)
        with ([1;0] *> [0]^^(S n) *> [1;1;1;1;1;1;1] *> rs Y' r)
        by (change ([0;1;1;1;1] *> [1;1;1] *> rs Y' r) with (0 >> [1;1;1;1;1;1;1] *> rs Y' r);
            rewrite zeros_snoc'; reflexivity).
      apply evstep_refl.
Qed.
Lemma death_generic l K n IN D r :
  (forall l' r', l' <* <[1;1;0;0] {{C}}> IN *> r' -[tm]->+ l' {{C}}> ([1;0;0;0;0;0] ++ D) *> r') ->
  ls l K <* [1]^^(2 + n) <* [0;0] {{C}}> IN *> r -[tm]->+ CHr l K (repeat Tp (4 + n)) (D *> r).
Proof.
  intro Hc. eapply progress_evstep_trans.
  - apply (Hc ([1]^^n *> ls l K) r).
  - eapply evstep_trans.
    + apply (wipe_ev n (ls l K) ([0;0;0;0;0] *> D *> r)).
    + unfold CHr. rewrite rs_rep_nil.
      replace ([1] *> [0]^^n *> [0;0;0;0;0] *> D *> r) with ([1;0] *> [0]^^(4 + n) *> D *> r).
      * apply evstep_refl.
      * change ([0;0;0;0;0] *> D *> r) with (0 >> 0 >> 0 >> 0 >> 0 >> D *> r).
        rewrite !zeros_snoc'. reflexivity.
Qed.
Theorem death_100_e l K n r : cfgr (ls l K) (2 + n) [T1;T0;T0] ([0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;0;1;1;1;1;1;1;1] r (fun l' r' => c_death_100_e l' r')). Qed.
Theorem death_100_1 l K n r : cfgr (ls l K) (2 + n) [T1;T0;T0] ([1;0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] r (fun l' r' => c_death_100_1 l' r')). Qed.
Definition XP : list rt := [Tp;T1;T0;T1;T0;T1;T1;T1;T0;T0;T1;T0;T0;T0;T1;T0;T1;T1;T1;T1;T0;Tp;T1;T1;T0;T1;Tp;T1;T1;Tp;T1;T0;T0].
Theorem leftend_P g r :
  CHr 0inf [] (repeat Tp (219 + g)) r -[tm]->+ cfgr 0inf 156 XP ([1] *> [0]^^g *> r).
Proof.
  unfold CHr, cfgr, base. rewrite rs_rep_nil.
  replace ([0]^^(219 + g) *> r) with ([0]^^219 *> [0]^^g *> r)
    by (rewrite <- Str_app_assoc, <- lpow_add; reflexivity).
  apply c_leftend_P.
Qed.
Definition fw (K : list nat) (W : list rt) := fold_left (fun W t => wstep t W) K W.
Lemma fw_snoc K t W : fw (K ++ [t]) W = wstep t (fw K W).
Proof. unfold fw. rewrite fold_left_app. reflexivity. Qed.
Theorem stack_to_leftend_P K t W r : Forall (le 2) K -> startsPO' W = true -> 221 <= t ->
  CHr 0inf (K ++ [t]) W r -[tm]->+
  cfgr 0inf 156 XP ([1] *> [0]^^(t - 221) *> rs (T1 :: tl0 (fw K W)) r).
Proof.
  intros HK HW Ht.
  eapply evstep_progress_trans.
  - apply resume_leftend; [apply Forall_app; split; [exact HK | constructor; [lia | constructor]] | exact HW].
  - fold (fw (K ++ [t]) W). rewrite fw_snoc. unfold wstep.
    replace (t - 2) with (219 + (t - 221)) by lia.
    unfold CHr. rewrite rs_repP. rewrite <- rs_rep_nil.
    change (rs (repeat Tp (219 + (t - 221))) (rs (T1 :: tl0 (fw K W)) r))
      with (rs (repeat Tp (219 + (t - 221))) (rs (T1 :: tl0 (fw K W)) r)).
    apply (leftend_P (t - 221) (rs (T1 :: tl0 (fw K W)) r)).
Qed.
