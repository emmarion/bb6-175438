From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial lin3m1_shed lin3s2_train lin3w_episodes.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3b2_rle lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e23_end.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition Fin (v : side) : Prop := exists X : list run, v = den X 0inf.
Lemma Fin_den X : Fin (den X 0inf).
Proof. exists X. reflexivity. Qed.
Lemma Fin_app (l : list Sym) v : Fin v -> Fin (l *> v).
Proof.
  intros [X ->]. induction l as [|a l [Y IH]]; [exists X; reflexivity|].
  exists ((a, 1%N) :: Y). cbn [den]. rewrite <- IH. reflexivity.
Qed.
Lemma Fin_pow n v : Fin v -> Fin ([S0]^^n *> v).
Proof. intros [X ->]. exists ((S0, N.of_nat n) :: X). cbn [den]. rewrite Nat2N.id. reflexivity. Qed.
Lemma Fin_trainR T : forall v, Fin v -> Fin (trainR T v).
Proof.
  induction T as [|h T IH]; intros v Hv; [exact Hv|].
  cbn [trainR]. apply Fin_app, Fin_pow, IH, Hv.
Qed.
Section BodyF.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation SA := (SA p KAc gA0 gB0).
Local Notation gd := (gd p).
Local Notation eAend := (eAend p gA0 gB0).
Local Notation GN := (GN p gA0 gB0).
Local Notation n3 := (n3 p gA0 gB0).
Local Notation eBend := (eBend p gA0 gB0).
Local Notation FbN := (FbN p gA0 gB0).
Local Notation CycOK := (CycOK p gA0 gB0 NA NB).
Definition MemoBf : Prop := forall n v, Fin v -> NB <= n ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> mk6 *> [S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p))) (tc t1 *> [S0]^^gB0 *> mk6 *> [S0]^^n *> v).
Definition MemoAf : Prop := forall n v, Fin v -> NA <= n ->
  Barr0 (retS KBc ([S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p)))) (tc t1 *> [S0]^^gA0 *> mk6 *> [S0]^^n *> v).
Theorem cycle_runF k x Fb R : Fin R -> MemoAf -> MemoBf -> CycOK k x Fb ->
  SA k Fb R -[tm]->+ SA (S k) (FbN k x) (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
Proof.
  intros HR MA MB [HAa HAs HF HBa HBs HKd HNB HNA].
  set (Dth := fun (f : nat) (r : side) => trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^f *> r)).
  set (X := WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  pose proof (walk_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k gd (ls 0inf (KAc ++ KA)) (Dth (N.to_nat Fb) R) HAa HAs) as W1.
  rewrite <- (gA0_eq p Hp gA0 gB0) in W1. fold (eAend k) in W1.
  change (map (fun i => lin3s2_train.mmem (S p) (eA i)) (seq 0 (S k))) with (map mA (seq 0 (S k))) in W1.
  rewrite <- ls_app' in W1.
  destruct (HF 0inf (dstk (map mA (seq 0 (S k))) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  replace (N.to_nat (GN k)) with (Z.to_nat (Uout (S p) + eAend k)) in W2 by (unfold lin3e23_body.GN; lia).
  assert (En : 3 + (3 * rho + nE) = n3 k x) by (unfold lin3e23_body.n3; lia).
  rewrite En in W2. fold X in W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 k)) (n3 k x) X HKA) as W3.
  change (mA 0 :: map mA (seq 1 k)) with (map mA (seq 0 (S k))) in W3.
  rewrite (seq_map_shift mA k), map_map in W3. change (fun i => S (mA (S i))) with HB in W3.
  pose proof (walk_seq p Hp eB HB (eB_S p gA0 gB0) k (n3 k x) (ls 0inf (KBc ++ KA)) X HBa HBs) as W5.
  rewrite <- (gB0_eq p Hp gA0 gB0) in W5. fold (eBend k x) in W5.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 (S k))) with (map mB (seq 0 (S k))) in W5.
  rewrite <- ls_app' in W5.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [n3 k x]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 k) ++ [n3 k x]) X)).
  { destruct (map HB (seq 0 k) ++ [n3 k x]) as [|h T] eqn:EL.
    - destruct (map HB (seq 0 k)); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h (trainR T X) (Fin_trainR T X HX) HNB). }
  destruct HBs as (_ & _ & _ & HBpos).
  pose proof (lin3m1_shed.train_free_x p (eBend k x) (Z.to_nat (Uout p + eBend k x)) 0inf []
                (dstk (map mB (seq 0 (S k))) ++ KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold lin3e23_body.eBend; lia) HKd) as W6.
  cbn [app] in W6.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W6. cbn [hd tl lin3w_episodes.fw fold_left] in W6.
  rewrite (rs_tl0_rep 6) in W6.
  change lin3d27_death.Ddeath with Dd in W6.
  rewrite death_tail in W6.
  change (6 * Lp p) with gd in W6.
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 k)) (gd - 1)
                ([S0] *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eBend k x - Kd p)) *> X)) HKB) as W7.
  change (mB 0 :: map mB (seq 1 k)) with (map mB (seq 0 (S k))) in W7.
  eapply evstep_progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  eapply progress_evstep_trans; [exact W3|].
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep.
  eapply progress_trans; [exact W6|].
  eapply progress_evstep_trans; [exact W7|].
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  rewrite trainR_snoc0 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 k)) ++ [gd])
                 (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eBend k x - Kd p)) *> X)))).
  { apply Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  unfold lin3e23_body.SA.
  replace (N.to_nat (FbN k x)) with (Z.to_nat (eBend k x - Kd p)) by (unfold lin3e23_body.FbN; lia).
  change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app trainR].
  rewrite (map_map mB S) in W8 |- *. change (fun i => S (mB i)) with HA in W8 |- *.
  exact W8.
Qed.
Variable xq : nat -> N.
Lemma Fin_RS k0 Fb0 R0 n : Fin R0 -> Fin (RS p gA0 gB0 xq k0 Fb0 R0 n).
Proof. intro H. induction n as [|n IH]; [exact H|]. cbn [RS]. apply Fin_app, Fin_pow, IH. Qed.
Theorem counter_runF k0 Fb0 R0 n : Fin R0 -> MemoAf -> MemoBf ->
  (forall d, d < n -> CycOK (k0 + d) (xq (k0 + d)) (FbS p gA0 gB0 xq k0 Fb0 d)) ->
  SA k0 Fb0 R0 -[tm]->* SA (k0 + n) (FbS p gA0 gB0 xq k0 Fb0 n) (RS p gA0 gB0 xq k0 Fb0 R0 n).
Proof.
  intros HR MA MB. induction n as [|n IH]; intro HC.
  - rewrite Nat.add_0_r. apply evstep_refl.
  - eapply evstep_trans; [apply IH; intros d Hd; apply HC; lia|].
    rewrite Nat.add_succ_r. apply progress_evstep.
    exact (cycle_runF (k0 + n) (xq (k0 + n)) (FbS p gA0 gB0 xq k0 Fb0 n) (RS p gA0 gB0 xq k0 Fb0 R0 n)
             (Fin_RS k0 Fb0 R0 n HR) MA MB (HC n ltac:(lia))).
Qed.
Definition MemoB0f (NB0 : nat) : Prop := forall n v, Fin v -> NB0 <= n ->
  Barr0 (retS KAc ([S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> [S0]^^(n - (S (mA 0) - gB0)) *> v).
Theorem cycle0_runF NB0 x G Fb R : Fin R ->
  MemoAf -> MemoB0f NB0 -> FreshRun p x G Fb ->
  NB0 <= Z.to_nat (aOf p x G - 2) -> NA <= gd ->
  (Kd p <= Z.of_nat (Z.to_nat (aOf p x G - 2) - (S (mA 0) - gB0)) - Uout p)%Z ->
  Start p KAc G Fb R -[tm]->+
  SA 0 (Z.to_N (Z.of_nat (Z.to_nat (aOf p x G - 2) - (S (mA 0) - gB0)) - Uout p - Kd p))
     (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
Proof.
  intros HR MA MB HF HNB HNA HKd.
  set (n0 := Z.to_nat (aOf p x G - 2)) in *.
  set (dB := S (mA 0) - gB0) in *.
  set (y := (Z.of_nat (n0 - dB) - Uout p)%Z) in *.
  set (X := WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  destruct (HF 0inf (KAc ++ KA) R) as (rho & nE & Ea & W1).
  assert (En : 3 + (3 * rho + nE) = n0) by (unfold n0; lia).
  rewrite En in W1. fold X in W1.
  pose proof (ret_run KAc (repeat Tp (S n0)) X HKA eq_refl) as W2. rewrite rs_tl0_rep in W2.
  pose proof (MB n0 X HX HNB) as W3. fold dB in W3.
  pose proof (lin3m1_shed.train_free_x p y (n0 - dB) 0inf [] (KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold y; lia) HKd) as W4.
  cbn [app] in W4.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W4. cbn [hd tl lin3w_episodes.fw fold_left] in W4.
  rewrite (rs_tl0_rep 6) in W4. change lin3d27_death.Ddeath with Dd in W4. rewrite death_tail in W4.
  change (6 * Lp p) with gd in W4.
  set (Y := trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (y - Kd p)) *> X)) in *.
  assert (HY : Fin Y) by (apply Fin_trainR, Fin_app, Fin_pow, HX).
  pose proof (ret_run KBc (repeat Tp (S (gd - 1))) ([S0] *> Y) HKB eq_refl) as W5. rewrite rs_tl0_rep in W5.
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  assert (E0 : [S0]^^(gd - 1) *> [S0] *> Y = [S0]^^gd *> Y).
  { replace gd with (S (gd - 1)) at 2 by lia.
    change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W5.
  pose proof (MA gd Y HY HNA) as W6.
  eapply progress_trans; [exact W1|].
  eapply progress_evstep_trans; [exact W2|].
  eapply evstep_trans; [exact W3|].
  apply progress_evstep.
  eapply progress_trans; [exact W4|].
  eapply progress_evstep_trans; [exact W5|].
  unfold lin3e23_body.SA. cbn [seq map app trainR].
  replace (N.to_nat (Z.to_N (y - Kd p))) with (Z.to_nat (y - Kd p)) by lia.
  exact W6.
Qed.
End BodyF.
Local Open Scope Z_scope.
Section SeqF.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Theorem counter_okF KAc KBc k0w jw j0 k0 n Fb0 R0 : Fin R0 -> Forall (le 2) KAc -> Forall (le 2) KBc ->
  MemoAf p KAc KBc gAn (Z.to_nat NA) -> MemoBf p KAc KBc gAn gBn (Z.to_nat NB) ->
  winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  (2 * (k0 + n) + kap + 2 <= S p)%nat -> bodyB p c K kap gA0 gB0 NA NB k0 n Fb0 = true ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->*
  SA p KAc gAn gBn (k0 + n) (FbQ p c K kap gA0 gB0 k0 Fb0 n) (RS p gAn gBn (xqN kap) k0 Fb0 R0 n).
Proof.
  intros HR HKA HKB MA MB HW Hk HP Hj HB. unfold bodyB in HB. apply andb_prop in HB as [HB1 HB2].
  assert (HAff : forall i, (i < k0 + n - 1)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. apply (affL_ok p c gA0 gB0 Hp (k0 + n - 1) O HB1). lia. }
  pose proof (spL_ok p c K kap gA0 gB0 NA NB Hp n k0 Fb0 HB2) as HSp.
  assert (HCy : forall d, (d < n)%nat ->
            CycOK p gAn gBn (Z.to_nat NA) (Z.to_nat NB) (k0 + d) (xqN kap (k0 + d)) (FbQ p c K kap gA0 gB0 k0 Fb0 d) /\
            FbN p gAn gBn (k0 + d) (xqN kap (k0 + d)) = Z.to_N (FbZ p c K kap gA0 gB0 (k0 + d))).
  { intros d Hd.
    apply (cyc_ok p c K kap gA0 gB0 NA NB Hp HgA HgB HC HK k0w jw j0 (k0 + d) (FbQ p c K kap gA0 gB0 k0 Fb0 d) HW Hk HP);
      [lia | | apply HSp; exact Hd].
    intros i Hi. apply HAff. lia. }
  assert (HFb : forall d, (d <= n)%nat -> FbS p gAn gBn (xqN kap) k0 Fb0 d = FbQ p c K kap gA0 gB0 k0 Fb0 d).
  { intros [|d] Hd; [reflexivity|]. cbn [FbS FbQ]. unfold FbS. apply (HCy d). lia. }
  rewrite <- (HFb n (le_n n)).
  apply (counter_runF p Hp KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB (xqN kap) k0 Fb0 R0 n HR MA MB).
  intros d Hd. rewrite (HFb d ltac:(lia)). apply (HCy d Hd).
Qed.
Theorem start_okF NB0 KAc KBc k0w jw j0 Fb0 R : Fin R -> Forall (le 2) KAc -> Forall (le 2) KBc ->
  MemoAf p KAc KBc gAn (Z.to_nat NA) -> MemoB0f p KAc KBc gAn gBn (Z.to_nat NB0) ->
  winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat -> c0B p c K kap gA0 gB0 NA NB0 Fb0 = true ->
  Start p KAc (Z.to_N (G0Z p K kap)) Fb0 R -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (Fb1Z p c K kap gA0 gB0))
     (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K (x0N kap) Fb0)) *> R).
Proof.
  intros HR HKA HKB MA MB HW Hk HP HB.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (kOK_ok p K HK) as (EE & Ea & Eg).
  unfold c0B in HB. repeat (apply andb_prop in HB as [HB ?]).
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  end.
  assert (HF : FreshRun p (x0N kap) (Z.to_N (G0Z p K kap)) Fb0).
  { apply (counter_all p k0w jw kap j0 HW Hk HP O ltac:(lia) (Z.to_N (G0Z p K kap)) Fb0).
    - lia.
    - assumption.
    - rewrite EE. fold (x0N kap). unfold G0Z in *. lia.
    - fold (x0N kap). rewrite Eg. assumption. }
  destruct (z_eq p c gA0 gB0 Hp HgA HgB HC O (fun i (Hi : (i < 0)%nat) => ltac:(lia)) O (le_n O)) as [E0 _].
  pose proof (mmem_S (S p) (eA p (Z.to_nat gA0) (Z.to_nat gB0) 0)) as M. rewrite E0, ECA in M. unfold muZ in M.
  fold (WA p) in M.
  match goal with H : 1 <= WA p - cCA c - 3 * zA p c gA0 gB0 0 |- _ => specialize (M H) end.
  rewrite <- E0 in M at 1. fold (mA p (Z.to_nat gA0) (Z.to_nat gB0) 0) in M.
  pose proof (lin3d32_climb.six_Lp p) as E6. fold (gd p) in E6. fold (gdZ p) in E6.
  pose proof (cycle0_runF p Hp KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NA) HKA HKB (xqN kap) (Z.to_nat NB0) (x0N kap)
                (Z.to_N (G0Z p K kap)) Fb0 R HR MA MB HF) as W.
  rewrite Ea, EUB, EKd, Eg in W. fold (n0Z p K kap) in W.
  set (mm := mA p (Z.to_nat gA0) (Z.to_nat gB0) 0) in *. unfold Fb1Z, y0Z, dBZ in *.
  set (h := WA p - cCA c - 3 * zA p c gA0 gB0 0) in *.
  replace (Z.of_nat (Z.to_nat (n0Z p K kap) - (S mm - Z.to_nat gB0)) - cUB c - cKd c)
    with (n0Z p K kap - (h - gB0) - cUB c - cKd c) in W by lia.
  apply W; lia.
Qed.
Lemma mA0_eq : 1 <= WA p - cCA c - 3 * zA p c gA0 gB0 0 ->
  Z.of_nat (S (mA p gAn gBn 0)) = WA p - cCA c - 3 * zA p c gA0 gB0 0.
Proof.
  intro H. destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (z_eq p c gA0 gB0 Hp HgA HgB HC O (fun i (Hi : (i < 0)%nat) => ltac:(lia)) O (le_n O)) as [E0 _].
  pose proof (mmem_S (S p) (eA p (Z.to_nat gA0) (Z.to_nat gB0) 0)) as M. rewrite E0, ECA in M. unfold muZ in M.
  fold (WA p) in M. specialize (M H). rewrite <- E0 in M at 1. exact M.
Qed.
End SeqF.
Local Close Scope Z_scope.
Section Inst.
Variables (p : nat) (KAc KBc : list nat) (gA0 gB0 : nat) (gSB gB1 gSA gA1 : N).
Hypothesis RB : forall G X, (gSB <= G)%N ->
  Barr0 (retS KAc ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> [S0]^^(N.to_nat (gB1 + (G - gSB))) *> den X 0inf).
Hypothesis RA : forall G X, (gSA <= G)%N ->
  Barr0 (retS KBc ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
       (tc t1 *> [S0]^^(N.to_nat gA1) *> mk6 *> [S0]^^(N.to_nat G) *> den X 0inf).
Hypothesis EB : N.to_nat gSB = S (mA p gA0 gB0 0).
Hypothesis EgB : N.to_nat gB1 = gB0.
Hypothesis EgA : N.to_nat gA1 = gA0.
Hypothesis HBle : (gB1 <= gSB)%N.
Lemma memoBf_of NB : MemoBf p KAc KBc gA0 gB0 NB.
Proof using RB EB EgB.
  intros n v [X ->] _. pose proof (RB gSB ((S1, 6%N) :: (S0, N.of_nat n) :: X) (N.le_refl _)) as R.
  cbn [den] in R. rewrite Nat2N.id in R.
  replace (N.to_nat (gB1 + (gSB - gSB))) with gB0 in R by (clear - EgB; lia). rewrite EB in R. exact R.
Qed.
Lemma memoB0f_of NB0 : N.to_nat gSB <= NB0 -> MemoB0f p KAc KBc gA0 gB0 NB0.
Proof using RB EB EgB HBle.
  intros H0 n v [X ->] Hn. pose proof (RB (N.of_nat n) X ltac:(clear - H0 Hn; lia)) as R. rewrite Nat2N.id in R.
  replace (N.to_nat (gB1 + (N.of_nat n - gSB))) with (n - (S (mA p gA0 gB0 0) - gB0)) in R by (clear - EB EgB HBle H0 Hn; lia).
  exact R.
Qed.
Lemma memoAf_of NA : N.to_nat gSA <= NA -> MemoAf p KAc KBc gA0 NA.
Proof using RA EgA.
  intros H0 n v [X ->] Hn. pose proof (RA (N.of_nat n) X ltac:(clear - H0 Hn; lia)) as R. rewrite Nat2N.id, EgA in R. exact R.
Qed.
End Inst.
