From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial lin3s2_train lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3d42_bend lin3e23_body lin3e23_end lin3e25_body lin3e25_stop lin3e55_reent.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition OffOvf (M : nat) (Hs : list nat) (PE : nat) (G g : N) (a : Z) (g' : nat) : Prop := forall l K rr,
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) 2 (enc (phiO M (lin3d44_partial.fresh M)))
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR Hs (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE)))) (WOv PE *> [S0]^^g' *> rr).
Definition OffPass (M : nat) (Hs : list nat) (Pm : nat) (G g : N) (cc : nat) (toks : list nat) : Prop := forall l R,
  cfgR l 2 (enc (phiO M (lin3d44_partial.fresh M)))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR Hs (Dd *> [S0]^^(N.to_nat g) *> WOv (S Pm) *> [S0]^^cc *> R)) -[tm]->+
  cfgR (ls l toks) 2 (enc (phiO Pm (2 * Lp Pm - 2))) R.
Lemma LpN_nat6 q : N.to_nat (6 * LpN q) = 6 * Lp q.
Proof. rewrite LpN_eq. lia. Qed.
Lemma mshedB_2 q : lin3d42_bend.mshedB q 2 = 6 * Lp q - 1.
Proof. unfold lin3d42_bend.mshedB. pose proof (Lp_pos1 q). lia. Qed.
Section Even.
Variable p : nat.
Hypothesis Hp : 3 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation gd := (gd p).
Local Notation fresh := lin3d44_partial.fresh.
Local Notation hc := lin3d32_climb.hc.
Variable k : nat.
Hypothesis Hk : 1 <= k.
Definition LA : side := ls 0inf (dstk (map mA (seq 0 k)) ++ KAc ++ KA).
Definition StopCfg (Fb : N) (R : side) : Q * tape :=
  cfgR LA 2 (enc (phiO (S p) (fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA k)) *> trainR (hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Lemma walkA Y : (forall i, i < k -> mOK (S p) (eA i) (HA i)) ->
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (fresh (S p)))) (tc t1 *> [S0]^^gA0 *> trainR (map HA (seq 0 k)) Y) -[tm]->*
  cfgR LA 2 (enc (phiO (S p) (fresh (S p)))) (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA k)) *> Y).
Proof using Hp Hk.
  intro HA1.
  pose proof (walk_run (S p) ltac:(lia) (map HA (seq 0 k) ++ []) (eA 0) (ls 0inf (KAc ++ KA)) Y) as W.
  rewrite (wEnd_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k 0 []) in W.
  rewrite (wMs_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k 0 []) in W.
  cbn [Nat.add wEnd wMs] in W. rewrite !app_nil_r in W. rewrite <- (gA0_eq p ltac:(lia) gA0 gB0), <- ls_app' in W.
  apply W. rewrite <- (app_nil_r (map _ _)).
  apply (wOK_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k 0 []).
  - intros i Hi. apply HA1. lia.
  - exact I.
Qed.
Variables (Gs Fb : N) (e st1 st2 : Z) (a1 : Z) (g1 : nat) (GB : N) (e2 st3 : Z) (cc : nat) (toks : list nat).
Let mR : nat := mRe (S p) e (6 * Lp p).
Let n3 : nat := Z.to_nat (a1 - 2).
Let hM : nat := S (lin3s2_train.mmem (p - 1) e2).
Let Fb2 : nat := Z.to_nat (st3 - Kd (p - 1)).
Hypothesis HAff : forall i, i < k -> mOK (S p) (eA i) (HA i).
Hypothesis HGs : Z.of_N Gs = (Uout (S p) + eA k)%Z.
Hypothesis HR1 : reentChk (S p) Gs (6 * LpN p) (6 * LpN (p - 1)) = Some (e, st1).
Hypothesis HO1 : OffOvf (S (S p)) (hc (p - 2)) (2 * p + 4) (Z.to_N (Uout (S (S p)) + st1)) Fb a1 g1.
Hypothesis Ha1 : (5 <= a1)%Z.
Hypothesis HNB : NB <= hd O (map HB (seq 0 (k - 1)) ++ [S mR; n3]).
Hypothesis HBa : forall i, i < k - 1 -> mOK p (eB i) (HB i).
Hypothesis HBs : mOK p (eB (k - 1)) (S mR).
Hypothesis HGB : Z.of_N GB = (Uout p + stepm p (eB (k - 1)) (S mR))%Z.
Hypothesis HBE : bevenChk p GB (Z.to_N (a1 - 2)) = Some (e2, st3).
Hypothesis HNA : NA <= HA 0.
Hypothesis HR2 : reentChk (S p) Gs (6 * LpN p) (N.of_nat hM) = Some (e, st2).
Hypothesis HO2 : OffPass (S (S p)) (hc (p - 1)) (2 * p + 3) (Z.to_N (Uout (S (S p)) + st2)) (N.of_nat Fb2) cc toks.
Hypothesis Hcc : cc <= g1.
Definition EvenEnd (R : side) : Q * tape :=
  cfgR (ls (ls LA [2; 3 + mR]) toks) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) ([S0]^^(g1 - cc) *> R).
Definition X1 (R : side) : side := WOv (2 * p + 4) *> [S0]^^g1 *> R.
Definition Mid (R : side) : Q * tape :=
  lin3w_wipe.CHr 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA) (repeat Tp (S (lin3d42_bend.mshedB p 2)))
    ([S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X1 R))).
Lemma even_half1 R : Fin R -> MemoBf p KAc KBc gA0 gB0 NB -> StopCfg Fb R -[tm]->+ Mid R.
Proof using All.
  intros HR MB.
  assert (HX : Fin (X1 R)) by (apply Fin_app, Fin_pow, HR).
  unfold StopCfg. rewrite (hc_p p ltac:(lia)), (hc_p (p - 1) ltac:(lia)).
  replace (p - 1 - 1) with (p - 2) by lia.
  set (Y := trainR (hc (p - 2)) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
  change (trainR (6 * Lp p :: 6 * Lp (p - 1) :: hc (p - 2)) (Dd *> [S0]^^(N.to_nat Fb) *> R))
    with (trainR [6 * Lp p; 6 * Lp (p - 1)] Y).
  destruct (reent_run (S p) Gs (6 * LpN p) (6 * LpN (p - 1)) e st1 LA Y ltac:(lia) HR1) as (Ee & Est & Hst & W1).
  rewrite !LpN_nat6 in W1. fold mR in W1.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W1 by lia.
  unfold LA in W1. rewrite <- ls_app' in W1.
  destruct (HO1 0inf ([2; 3 + mR] ++ dstk (map mA (seq 0 k)) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  rewrite Z_N_nat in W2.
  assert (En : 3 + (3 * rho + nE) = n3) by (unfold n3; lia).
  rewrite En in W2. fold (X1 R) in W2. cbn [ls] in W2.
  assert (Eseq : seq 0 k = O :: seq 1 (k - 1)) by (destruct k as [|k']; [lia|]; cbn [seq]; f_equal; f_equal; lia).
  assert (EK : [2; 3 + mR] ++ dstk (map mA (seq 0 k)) ++ KAc ++ KA =
               dstk (mA 0 :: (map mA (seq 1 (k - 1)) ++ [mR])) ++ KAc ++ KA).
  { rewrite app_assoc. f_equal. rewrite <- dstk_snoc'. rewrite Eseq. reflexivity. }
  rewrite EK in W1, W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 (k - 1)) ++ [mR]) n3 (X1 R) HKA) as W3.
  assert (ET : map S (map mA (seq 1 (k - 1)) ++ [mR]) ++ [n3] = map HB (seq 0 (k - 1)) ++ [S mR; n3]).
  { rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity. }
  rewrite ET in W3.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n3]) (X1 R))) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n3]) (X1 R))).
  { destruct (map HB (seq 0 (k - 1)) ++ [S mR; n3]) as [|h T] eqn:EL.
    - destruct (map HB (seq 0 (k - 1))); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h (trainR T (X1 R)) (Fin_trainR T _ HX) HNB). }
  pose proof (walk_seq p ltac:(lia) eB HB (eB_S p gA0 gB0) (k - 1) (S mR) (ls 0inf (KBc ++ KA)) (trainR [n3] (X1 R)) HBa HBs) as W5.
  rewrite <- (gB0_eq p ltac:(lia) gA0 gB0) in W5.
  replace (S (k - 1)) with k in W5 by lia.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 k)) with (map mB (seq 0 k)) in W5.
  rewrite <- ls_app', <- trainR_app, <- app_assoc in W5. cbn [app] in W5.
  destruct (beven_run p GB (Z.to_N (a1 - 2)) e2 st3 (ls 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA)) 2 (X1 R) HBE)
    as (p' & EP & Hp' & Ee2 & Est3 & HKd & W6).
  assert (EP1 : S p' = p - 1) by lia. rewrite EP1 in W6.
  replace (N.to_nat (Z.to_N (a1 - 2))) with n3 in W6 by (unfold n3; lia).
  replace (N.to_nat GB) with (Z.to_nat (Uout p + stepm p (eB (k - 1)) (S mR))) in W6 by lia.
  cbn [trainR] in W5.
  eapply progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  eapply progress_evstep_trans; [exact W3|].
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep. exact W6.
Qed.
Lemma even_half2 R : Fin R -> MemoAf p KAc KBc gA0 NA -> Mid R -[tm]->+ EvenEnd R.
Proof using All.
  intros HR MA.
  assert (HX : Fin (X1 R)) by (apply Fin_app, Fin_pow, HR).
  assert (Eseq : seq 0 k = O :: seq 1 (k - 1)) by (destruct k as [|k']; [lia|]; cbn [seq]; f_equal; f_equal; lia).
  unfold Mid.
  set (Y := trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X1 R)).
  assert (EY : [S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
                 (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X1 R)) = [S0] *> trainR [hM] Y).
  { cbn [map trainR]. rewrite (rs_tl0_rep 6). change Ddeath with Dd. rewrite death_tail. reflexivity. }
  rewrite EY. rewrite Eseq. cbn [map].
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 (k - 1))) (lin3d42_bend.mshedB p 2) ([S0] *> trainR [hM] Y) HKB) as W7.
  rewrite mshedB_2 in W7 |- *.
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  change (6 * Lp p) with gd in W7 |- *.
  rewrite trainR_snoc0 in W7 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 (k - 1))) ++ [gd]) (trainR [hM] Y))).
  { apply Fin_trainR, Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  pose proof (walkA (trainR [gd; hM] Y) HAff) as W9.
  rewrite Eseq in W9. cbn [map trainR] in W9.
  rewrite (map_map mB S) in W7, W8.
  change (fun i => S (mB i)) with HA in W7, W8.
  change (S (mB 0)) with (HA 0) in W7.
  rewrite trainR_app in W7, W8. cbn [trainR] in W7, W8.
  destruct (reent_run (S p) Gs (6 * LpN p) (N.of_nat hM) e st2 LA Y ltac:(lia) HR2) as (Ee & Est & Hst & W10).
  rewrite LpN_nat6, Nat2N.id in W10. fold mR in W10.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W10 by lia.
  change (6 * Lp p) with gd in W10. cbn [trainR] in W10.
  pose proof (HO2 (ls LA [2; 3 + mR]) ([S0]^^(g1 - cc) *> R)) as W11.
  rewrite Z_N_nat, Nat2N.id in W11.
  replace (2 * p + 4) with (S (2 * p + 3)) in * by lia.
  assert (EX : X1 R = WOv (S (2 * p + 3)) *> [S0]^^cc *> [S0]^^(g1 - cc) *> R).
  { unfold X1. replace (2 * p + 4) with (S (2 * p + 3)) by lia.
    replace g1 with (cc + (g1 - cc)) at 1 by lia. rewrite lpow_add, Str_app_assoc. reflexivity. }
  subst Y. rewrite EX in W7, W8, W9, W10 |- *.
  eapply progress_evstep_trans; [exact W7|].
  eapply evstep_trans; [exact W8|].
  eapply evstep_trans; [exact W9|].
  apply progress_evstep.
  eapply progress_trans; [exact W10|].
  exact W11.
Qed.
Theorem even_stop R : Fin R -> MemoAf p KAc KBc gA0 NA -> MemoBf p KAc KBc gA0 gB0 NB ->
  StopCfg Fb R -[tm]->+ EvenEnd R.
Proof using All.
  intros HR MA MB. eapply progress_trans; [exact (even_half1 R HR MB) | exact (even_half2 R HR MA)].
Qed.
End Even.
