(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb
 d27_to_s14_ffast e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e22_to_e57_ev e25_to_e67_next e29_to_e55_aoff
 e31_cert_to_cert e68_to_e71_cert e9_to_e16_pi r_to_t_count.
From L3 Require lin3e55_chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e68_child.
Import lin3t_round lin3b1_jump lin3m3_child lin3e19_cert lin3r13_psi lin3e19_land lin3e31_child lin3e68_cert.
Local Open Scope N_scope.
Theorem certW_dec P rho gbc Yg q0 Q s a1 m t2 k0 j : debB P = true -> certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebW P a1 m t2).
Proof.
  intros Hd H Hr Hg EY. destruct (debB_spec P Hd) as (Yd & Ed & EYd).
  exact (certW_ok P rho gbc Yg q0 Q s a1 m t2 k0 j _ Yd H Hr Hg EY Ed EYd).
Qed.
Local Open Scope Z_scope.
End lin3e68_child.

Module lin3e68_even.
Import lin3e55_aoff lin3e55_off.
Local Open Scope N_scope.
Definition YzE (q M : nat) (h T0 : Z) (g : N) : Z := (EvEo q M h T0 - (Z.of_N g - 4) + 2)%Z.
Definition YzF (M q : nat) (G g : N) : Z := (YF M q G g + 2)%Z.
End lin3e68_even.

Module lin3e70_child.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m3_child lin3e13_turn
 lin3e16_child lin3e19_cert lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_ddj lin3e22_fam lin3e19_land lin3e29_pass lin3e65_child lin3e67_pre
 lin3e68_cert lin3e68_child lin3e68_even lin3e9_unit lin3e17_word lin3e17_abs lin3e17_val lin3m2_ahalf lin3e22_aend lin3e55_aoff lin3e55_off
 lin3d18_frame.
Local Open Scope N_scope.
Theorem aoff_childUN q M hb w G (n : nat) g q0 Q s a1 m t2 k0c j (gs : nat) lb K0 R : (1 <= q)%nat -> (3 <= M + q)%nat ->
  let P := (M + q + 2)%nat in
  AOffOut q M hb w G n g (ls lb K0) (lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R) ->
  debB P = true ->
  let Yz := YzE q M (Z.of_nat (hdd hb)) (Ev w - Z.of_N (G - 2)) g in
  (0 <= Yz)%Z -> 7 <= g ->
  certWB P (Z.to_N Yz) q0 Q s a1 m t2 k0c j = true ->
  (debc P <= gs)%nat ->
  (Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs)%Z ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat /\
    (15 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) = UcR P (Yz - 4 * Z.of_nat (S P) - 10) 4)%Z /\
    (3 * (Z.of_nat nf + 3 * Z.of_N sf) =
       3 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0)
       + 3 * (Z.of_nat n + Z.of_N (cellsW w) + Z.of_N (absQ G (dtsN q)) + Z.of_nat (hdd hb))
       + 3 * (Z.of_N g - 4) + 2 * FF P + 30 * Z.of_nat P + 118)%Z /\
    (Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - Uout P - Kd P - 4)%Z /\
    cfgR (ls lb K0) n (reg hb w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q))
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (2 * P + 3) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> R).
Proof.
  intros Hq HMq P HA Hdeb Yz HY0 Hg HC Hcg Hroom.
  destruct HA as (u & nE & Hu & Lu & HE & EZ & EQ & R1).
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (EE & _).
  assert (LE : length (wEof hb u) = S P) by (rewrite wE_length, Lu; unfold P; lia).
  replace (M + q + 3)%nat with (S P) in R1 by (unfold P; lia).
  pose proof (cE_cellsW (S P) _ HE LE) as EcE.
  set (rho := idx (wEof hb u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (S P) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  set (c := debc P) in *.
  assert (EY : (Z.of_N (Z.to_N Yz) = psi (FE (S P) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S P) + 8) + 2)%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Yz, YzE. lia. }
  destruct (certW_dec P rho (g - 4) (Z.to_N Yz) q0 Q s a1 m t2 k0c j Hdeb HC ltac:(lia) ltac:(lia) EY)
    as (ct & sf & inc & hf & wf & Ech & HSf & EV).
  fold c in Ech.
  destruct (OSt_facts _ _ _ _ HSf) as (HsL & _).
  destruct (child_UV P rho (g - 4) ct _ sf 4 inc c (N.to_nat nE) Ech HsL) as (_ & EU & EN).
  assert (HsL' : (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat) by (rewrite LpN_eq in HsL; lia).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout P - Kd P - 4)).
  exists sf, (N.to_nat inc + N.to_nat nE)%nat, gf.
  split; [exact HsL'|]. split; [|split; [|split]].
  - rewrite EU. f_equal. rewrite Z2N.id in EY by exact HY0. lia.
  - rewrite (Vreg_cO (2 * P + 3) _ _ HsL') in EN. rewrite EcE in EN.
    change (Z.of_nat 4) with 4%Z in EN.
    set (UU := UO (2 * P + 3) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (2 * P + 3) 0) in *.
    set (FFv := FF P) in *. set (aq := absQ G (dtsN q)) in *.
    set (cwv := cellsW w) in *. set (cwe := cellsW (wEof hb u)) in *.
    clearbody UU CO FFv aq cwv cwe. clear - EN EQ Hg. lia.
  - unfold gf; lia.
  - eapply progress_trans; [exact R1|].
    rewrite WOv_D7.
    replace gs with (c + (gs - c))%nat at 1 by (clear - Hcg Hg c;lia).
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run P rho (g - 4) ct (2 * P + 3) sf 4 inc c lb K0 (N.to_nat nE) (gs - c) gf R Ech); unfold gf; (clear - Hcg Hg Hroom P c;lia).
Qed.
Definition cntE (M q : nat) (G : N) : Z :=
  let t := tailF M q G in (tS t + Z.of_N (tG t) + 4 + qKz (tq t - 1))%Z.
Theorem off_childUN M q k0 jw1 jw G g q0 Q s a1 m t2 k0c j (gs : nat) lb K0 R :
  offAllB M q k0 jw1 jw G g = true ->
  let P := (M + q + 2)%nat in
  debB P = true -> (0 <= YzF M q G g)%Z -> 7 <= g ->
  certWB P (Z.to_N (YzF M q G g)) q0 Q s a1 m t2 k0c j = true ->
  (debc P <= gs)%nat ->
  (Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs)%Z ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat /\
    (15 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) = UcR P (YzF M q G g - 4 * Z.of_nat (S P) - 10) 4)%Z /\
    (3 * (Z.of_nat nf + 3 * Z.of_N sf) =
       3 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) + 3 * cntE M q G
       + 3 * (Z.of_N g - 4) + 2 * FF P + 30 * Z.of_nat P + 118)%Z /\
    (Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - Uout P - Kd P - 4)%Z /\
    cfgR (ls lb K0) 2 (enc (phiO M (lin3d44_partial.fresh M)))
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (q - 1))
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (2 * P + 3) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> R).
Proof.
  intros H P Hdeb HY0 Hg HC Hcg Hroom.
  destruct (offAll_tail M q k0 jw1 jw G g H) as ((w' & n' & Hw' & Lw' & H1' & ET & ES & RT) & EMq & Hq' & HO).
  assert (HM : (1 <= M)%nat /\ (2 <= q)%nat).
  { unfold offAllB in H. cbv zeta in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. split; assumption. }
  destruct HM as [HM Hq].
  set (t := tailF M q G) in *.
  pose proof (offB_ok _ _ _ _ _ _ _ HO true w' n' (ls lb K0) (lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R) Hw' Lw' H1' ET) as HA.
  assert (EP : (tM t + tq t + 2 = P)%nat) by (unfold P; lia).
  rewrite <- EP in HA.
  pose proof (aoff_childUN (tq t) (tM t) true w' (tG t) n' g q0 Q s a1 m t2 k0c j gs lb K0 R Hq' ltac:(lia) HA) as HC2.
  cbv zeta in HC2. rewrite EP in HC2.
  change (Z.of_nat (hdd true)) with 0%Z in HC2. rewrite ET in HC2.
  assert (EYz : YzE (tq t) (tM t) 0 (tT t) g = YzF M q G g).
  { unfold YzE, YzF, YF, EvEF. cbv zeta. fold t. reflexivity. }
  rewrite EYz in HC2.
  destruct (HC2 Hdeb HY0 Hg HC Hcg Hroom) as (sf & nf & gf & HsL & EU & EN & Egf & Rn).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact EU|]. split; [|split; [exact Egf|]].
  - rewrite EN. rewrite (absQ_G (tq t) _ Hq'). unfold cntE. cbv zeta. fold t. rewrite <- qKz_eq.
    set (UU := UO (2 * P + 3) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (2 * P + 3) 0) in *.
    clearbody UU CO. clear - ES. lia.
  - destruct (fresh_reg M HM) as (ER & _). rewrite ER.
    replace (lin3d32_climb.hc (q - 1)) with (map N.to_nat (dtsN q)).
    2: { rewrite <- hc_dts. f_equal. f_equal. lia. }
    eapply evstep_progress_trans; [exact (RT (ls lb K0) _)|]. exact Rn.
Qed.
End lin3e70_child.

Module lin3e70_pre.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd
 lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3d42_bend lin3e23_body lin3e23_end lin3e25_body lin3e25_stop
 lin3e55_reent lin3e55_even.
Section PreE.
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
Hypothesis Hk : 2 <= k.
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0 NB.
Variables (Gs : N) (e : Z) (GB : N).
Let mR : nat := mRe (S p) e (6 * Lp p).
Local Notation LAk := (lin3e55_even.LA p KAc gA0 gB0 k).
Hypothesis HAff : forall i, i < k -> mOK (S p) (eA i) (HA i).
Hypothesis HGs : Z.of_N Gs = (Uout (S p) + eA k)%Z.
Hypothesis HNB : NB <= HB 0.
Hypothesis HBa : forall i, i < k - 1 -> mOK p (eB i) (HB i).
Hypothesis HBs : mOK p (eB (k - 1)) (S mR).
Hypothesis HGB : Z.of_N GB = (Uout p + stepm p (eB (k - 1)) (S mR))%Z.
Hypothesis HNA : NA <= HA 0.
Definition MidE (e2 st3 : Z) (X : side) : Q * tape :=
  lin3w_wipe.CHr 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA) (repeat Tp (S (lin3d42_bend.mshedB p 2)))
    ([S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (st3 - Kd (p - 1))) *> X))).
Definition ReCfg (st2 : Z) (Fb2 : nat) (X : side) : Q * tape :=
  cfgR (ls LAk [2; 3 + mR]) 2 (enc (phiO (S (S p)) (fresh (S (S p)))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S (S p)) + st2)) *> trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X)).
Lemma seq_k : seq 0 k = O :: seq 1 (k - 1).
Proof. destruct k as [|k']; [lia|]. cbn [seq]. f_equal. f_equal. lia. Qed.
Lemma hd_k h : hd O (map HB (seq 0 (k - 1)) ++ [S mR; h]) = HB 0.
Proof. destruct k as [|[|k']]; try lia. reflexivity. Qed.
Lemma bhalfE (h : nat) (e2 st3 : Z) X : Fin X -> bevenChk p GB (N.of_nat h) = Some (e2, st3) ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->+ MidE e2 st3 X.
Proof.
  intros HX HBE.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)).
  { pose proof (hd_k h) as Eh.
    destruct (map HB (seq 0 (k - 1)) ++ [S mR; h]) as [|h0 T] eqn:EL.
    - destruct (map HB (seq 0 (k - 1))); discriminate.
    - cbn [hd] in Eh. subst h0. cbn [trainR]. exact (MB (HB 0) (trainR T X) (Fin_trainR T _ HX) HNB). }
  pose proof (walk_seq p ltac:(lia) eB HB (eB_S p gA0 gB0) (k - 1) (S mR) (ls 0inf (KBc ++ KA)) (trainR [h] X) HBa HBs) as W5.
  rewrite <- (gB0_eq p ltac:(lia) gA0 gB0) in W5.
  replace (S (k - 1)) with k in W5 by lia.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 k)) with (map mB (seq 0 k)) in W5.
  rewrite <- ls_app', <- trainR_app, <- app_assoc in W5. cbn [app] in W5.
  destruct (beven_run p GB (N.of_nat h) e2 st3 (ls 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA)) 2 X HBE)
    as (p' & EP & Hp' & Ee2 & Est3 & HKd & W6).
  assert (EP1 : S p' = p - 1) by lia. rewrite EP1 in W6.
  rewrite Nat2N.id in W6.
  replace (N.to_nat GB) with (Z.to_nat (Uout p + stepm p (eB (k - 1)) (S mR))) in W6 by lia.
  cbn [trainR] in W5.
  eapply evstep_progress_trans; [exact W4|].
  eapply evstep_progress_trans; [exact W5|].
  exact W6.
Qed.
Lemma ahalfE (e2 st3 st2 : Z) X : Fin X ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  MidE e2 st3 X -[tm]->+ ReCfg st2 (Z.to_nat (st3 - Kd (p - 1))) X.
Proof.
  intros HX HR2.
  pose proof seq_k as Eseq.
  unfold MidE. set (Fb2 := Z.to_nat (st3 - Kd (p - 1))). set (hM := S (lin3s2_train.mmem (p - 1) e2)) in *.
  set (Y := trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X)).
  assert (EY : [S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
                 (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X)) = [S0] *> trainR [hM] Y).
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
  pose proof (walkA p Hp KAc gA0 gB0 k ltac:(lia) (trainR [gd; hM] Y) HAff) as W9.
  rewrite Eseq in W9. cbn [map trainR] in W9.
  rewrite (map_map mB S) in W7, W8.
  change (fun i => S (mB i)) with HA in W7, W8.
  change (S (mB 0)) with (HA 0) in W7.
  rewrite trainR_app in W7, W8. cbn [trainR] in W7, W8.
  destruct (reent_run (S p) Gs (6 * LpN p) (N.of_nat hM) e st2 LAk Y ltac:(lia) HR2) as (Ee & Est & Hst & W10).
  rewrite LpN_nat6, Nat2N.id in W10. fold mR in W10.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W10 by lia.
  change (6 * Lp p) with gd in W10. cbn [trainR] in W10.
  unfold ReCfg. fold Y.
  eapply progress_evstep_trans; [exact W7|].
  eapply evstep_trans; [exact W8|].
  eapply evstep_trans; [exact W9|].
  apply progress_evstep. exact W10.
Qed.
Definition K1E : list nat := [2; 3 + mR] ++ dstk (map mA (seq 0 k)).
Lemma K1E_dstk : K1E = dstk (mA 0 :: (map mA (seq 1 (k - 1)) ++ [mR])).
Proof. unfold K1E. rewrite <- dstk_snoc', seq_k. reflexivity. Qed.
Lemma retS_K1E (h : nat) X :
  retS (K1E ++ KAc) ([S0]^^h *> X) = retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X).
Proof.
  rewrite K1E_dstk, retS_app, retS_dstk. cbn [gtr]. rewrite gtr_train.
  rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma ret_K1E (n : nat) X :
  lin3w_wipe.CHr 0inf (K1E ++ KAc ++ KA) (repeat Tp (S n)) X -[tm]->+
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n]) X)).
Proof.
  rewrite K1E_dstk.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 (k - 1)) ++ [mR]) n X HKA) as W3.
  assert (ET : map S (map mA (seq 1 (k - 1)) ++ [mR]) ++ [n] = map HB (seq 0 (k - 1)) ++ [S mR; n]).
  { rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity. }
  rewrite ET in W3. exact W3.
Qed.
Lemma halfE (h : nat) (e2 st3 st2 : Z) X : Fin X -> bevenChk p GB (N.of_nat h) = Some (e2, st3) ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->+
  ReCfg st2 (Z.to_nat (st3 - Kd (p - 1))) X.
Proof.
  intros HX HBE HR2.
  eapply progress_trans; [exact (bhalfE h e2 st3 X HX HBE) | exact (ahalfE e2 st3 st2 X HX HR2)].
Qed.
Theorem memo_prefixE (t : nat) (e2 st3a st3b st2 : Z) (a : Z) (g' : nat) (G : nat) X : Fin X -> 3 <= t ->
  bevenChk p GB (N.of_nat (t - 2)) = Some (e2, st3a) ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  OffOvf (S (S p)) (hc (p - 1)) (2 * p + 5) (Z.to_N (Uout (S (S p)) + st2)) (Z.to_N (st3a - Kd (p - 1))) a g' ->
  (5 <= a)%Z ->
  bevenChk p GB (Z.to_N (a - 2)) = Some (e2, st3b) ->
  Barr0 (retS ([2; t] ++ K1E ++ KAc) ([S0]^^G *> X)) -[tm]->+
  ReCfg st2 (Z.to_nat (st3b - Kd (p - 1))) (WOv (2 * p + 5) *> [S0]^^g' *> mk6 *> [S0]^^G *> X).
Proof.
  intros HX Ht HBE1 HR2 HO Ha HBE2.
  set (X1 := mk6 *> [S0]^^G *> X).
  assert (HX1 : Fin X1) by (apply (Fin_app mk6), Fin_pow, HX).
  set (X2 := WOv (2 * p + 5) *> [S0]^^g' *> X1).
  assert (HX2 : Fin X2) by (apply Fin_app, Fin_pow, HX1).
  assert (E0 : retS ([2; t] ++ K1E ++ KAc) ([S0]^^G *> X) = retS (K1E ++ KAc) ([S0]^^(t - 2) *> X1)).
  { reflexivity. }
  rewrite E0, retS_K1E.
  eapply progress_trans; [exact (halfE (t - 2) e2 st3a st2 X1 HX1 HBE1 HR2)|].
  unfold ReCfg at 1.
  destruct (HO 0inf (K1E ++ KAc ++ KA) X1) as (rho & nE & Ea & W2).
  rewrite !Z_N_nat in W2. fold X2 in W2.
  assert (EL : ls LAk [2; 3 + mR] = ls 0inf (K1E ++ KAc ++ KA)).
  { unfold lin3e55_even.LA, K1E. rewrite <- ls_app', <- app_assoc. reflexivity. }
  rewrite EL.
  eapply progress_trans; [exact W2|].
  set (n3 := Z.to_nat (a - 2)).
  assert (En : 3 + (3 * rho + nE) = n3) by (unfold n3; lia).
  rewrite En.
  eapply progress_trans; [exact (ret_K1E n3 X2)|].
  replace (Z.to_N (a - 2)) with (N.of_nat n3) in HBE2 by (unfold n3; lia).
  exact (halfE n3 e2 st3b st2 X2 HX2 HBE2 HR2).
Qed.
End PreE.
End lin3e70_pre.

Module lin3e70_chk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d24_leftend lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd
 lin3d38_level0 lin3e16_child lin3e19_cert lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_body lin3e23_seq lin3e25_body
 lin3d18_frame lin3e55_even lin3e55_off lin3e55_chk lin3e65_child lin3e68_cert lin3e68_even lin3e70_pre lin3e70_child.
Definition isS {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Record EWit := mkEW { ek0 : nat; ej1 : nat; ejw : nat; eq0 : nat; eQ : nat; es : N; ea1 : nat; em : nat; et2 : nat; ek0c : nat; ej : nat }.
Section Chk.
Variables (p : nat) (c : cst) (k : nat) (gA0 gB0 NA NB : Z) (W : EWit).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Local Notation M2 := (S (S p)).
Definition eE : Z := Z.of_N (GsF p c k gA0 gB0) - UoN (S p).
Definition mRE : Z := mRzF p eE.
Definition GBE : N := GBF p c k gA0 gB0 eE.
Definition e2E : Z := Z.of_N GBE - UoN p - lin3m2_rcfg.KturnF (p - 1).
Definition st3E (h : N) : Z := lin3s2_train.stepZ (UoN (p - 1)) (lin3d39_inst.cAN (p - 1)) (lin3s2_train.pw2 (p - 1)) e2E h.
Definition hME : N := Z.to_N (hMzF p e2E).
Definition st2E : Z :=
  lin3s2_train.stepZ (UoN M2) (lin3d39_inst.cAN M2) (lin3s2_train.pw2 M2) (cstepN (S p) eE (6 * LpF p)) hME.
Definition G2E : N := G1F p st2E.
Definition KdmE : Z := lin3s6_kd.KdC (p - 1).
Definition FbT (h : N) : N := Z.to_N (st3E h - KdmE).
Definition bevB (h : N) : bool :=
  Nat.leb 3 p && (0 <=? e2E + UoN (p - 1)) && (e2E <=? - TN (p - 1)) && Z.even e2E && (0 <=? st3E h + UoN (p - 1)) &&
  (KdmE <=? st3E h).
Definition aE : Z := aF M2 p G2E.
Definition hbE : N := Z.to_N (aE - 2).
Definition gsE (t : N) : Z := gF M2 p G2E (FbT (t - 2)).
Definition YzL : Z := YzF M2 p G2E (FbT hbE).
Definition evC : bool :=
  Nat.leb 3 p && Nat.leb 2 k && (0 <=? gA0) && (0 <=? gB0) && cstOK p c && affL p c k (gA0 - cUA c) (gB0 - cUB c) &&
  isS (reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME) && (0 <=? mRE) &&
  (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) && (0 <=? eBpF p c k gA0 gB0 eE + cUB c) &&
  (0 <=? mmemZ (p - 1) e2E) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) && (5 <=? aE) &&
  bevB hbE.
Definition evT (t : N) : bool :=
  (3 <=? t)%N && bevB (t - 2) && offAllB M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT (t - 2)) &&
  ovfB M2 p G2E (FbT (t - 2)).
Definition chC : bool :=
  offAllB M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT hbE) && debB (2 * p + 4) && (0 <=? YzL) && (7 <=? FbT hbE)%N &&
  certWB (2 * p + 4) (Z.to_N YzL) (eq0 W) (eQ W) (es W) (ea1 W) (em W) (et2 W) (ek0c W) (ej W).
Definition roomE (t : N) : bool :=
  (Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 <=? gsE t) && (Z.of_nat (debc (2 * p + 4)) <=? gsE t).
Definition tpE15 : Z :=
  15 * (cO (4 * p + 11) 0 + Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 + 4 + lifeF M2 p G2E
        + Z.of_nat (lin3m3_ovf.cOvN (M2 + p + 3)) + KdmE - st3E 0 + 2)
  + UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4.
Definition N15E : Z :=
  UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * cntE M2 p G2E + 3 * (Z.of_N (FbT hbE) - 4) + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 238).
Definition K1Z : list nat := [2%nat; (3 + Z.to_nat mRE)%nat] ++ dstk (map (mA p gAn gBn) (seq 0 k)).
Lemma isS_some {A} (o : option A) : isS o = true -> exists x, o = Some x.
Proof. destruct o as [x|]; [intros _; exists x; reflexivity | discriminate]. Qed.
Lemma st3E_aff h : st3E h = st3E 0 + Z.of_N h.
Proof. unfold st3E, lin3s2_train.stepZ. lia. Qed.
Lemma reentE_val e st : reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME = Some (e, st) -> e = eE /\ st = st2E.
Proof. intro H. destruct (reentChk_val _ _ _ _ _ _ H) as [E1 E2]. split; [exact E1 | exact E2]. Qed.
Lemma KdmE_eq : KdmE = lin3m2_rcfg.KdF (p - 1).
Proof. unfold KdmE. apply lin3s6_kd.KdC_eq. Qed.
Lemma FbT_eq h : FbT h = Fb2F p (st3E h).
Proof. unfold FbT, Fb2F. rewrite KdmE_eq. reflexivity. Qed.
Lemma bevB_ok h : bevB h = true -> bevenChk p GBE h = Some (e2E, st3E h) /\ KdmE <= st3E h.
Proof.
  intro H. split.
  - unfold bevB in H. rewrite KdmE_eq in H. unfold bevenChk. cbv zeta.
    fold e2E. fold (st3E h). rewrite H. reflexivity.
  - unfold bevB in H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
Qed.
Lemma reentChk_pos P G H0 H1 e st : reentChk P G H0 H1 = Some (e, st) -> 0 <= st + UoN (S P).
Proof.
  unfold reentChk. cbv zeta. match goal with |- match ?x with _ => _ end = _ -> _ => destruct x end; [|discriminate].
  destruct (_ && _ && _)%bool eqn:Eb; [|discriminate]. intro E. injection E as _ <-.
  apply andb_prop in Eb as [_ Eb]. apply Z.leb_le in Eb. exact Eb.
Qed.
Lemma evC_facts : evC = true ->
  (3 <= p)%nat /\ (2 <= k)%nat /\ 0 <= gA0 /\ 0 <= gB0 /\ cstOK p c = true /\ affL p c k (gA0 - cUA c) (gB0 - cUB c) = true /\
  0 <= mRE /\ 0 <= eBpF p c k gA0 gB0 eE + cUB c /\ 0 <= mmemZ (p - 1) e2E /\
  5 <= aE /\ KdmE <= st3E hbE /\ 0 <= UoN M2 + st2E.
Proof.
  intro H. unfold evC in H. do 13 (apply andb_prop in H as [H ?]).
  repeat match goal with
  | Hx : Nat.leb _ _ = true |- _ => apply Nat.leb_le in Hx
  | Hx : Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
  end.
  match goal with Hx : isS (reentChk _ _ _ _) = true |- _ => apply isS_some in Hx; destruct Hx as [[e' st2] R2] end.
  destruct (reentE_val _ _ R2) as [_ Es1]. subst st2.
  pose proof (reentChk_pos _ _ _ _ _ _ R2) as HS.
  match goal with Hx : bevB _ = true |- _ => destruct (bevB_ok _ Hx) as [_ HKd] end.
  repeat split; try assumption. lia.
Qed.
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn (Z.to_nat NB).
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Theorem memo_stepE (t : N) (G : nat) X : evC = true -> evT t = true -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
  cfgR (ls 0inf (K1Z ++ KAc ++ KA)) 2 (enc (phiO M2 (lin3d44_partial.fresh M2)))
    (tc t1 *> [S0]^^(N.to_nat G2E) *> trainR (lin3d32_climb.hc (p - 1))
       (Dd *> [S0]^^(N.to_nat (FbT hbE)) *> WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gsE t)) *> mk6 *> [S0]^^G *> X)).
Proof.
  intros HC0 HT HX. unfold evC in HC0. unfold evT in HT.
  do 13 (apply andb_prop in HC0 as [HC0 ?]). do 3 (apply andb_prop in HT as [HT ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  end.
  match goal with H : cstOK _ _ = true |- _ => rename H into HC end.
  match goal with H : affL _ _ _ _ _ = true |- _ => rename H into HL end.
  match goal with H : isS (reentChk _ _ _ _) = true |- _ => apply isS_some in H; destruct H as [[e' st2] R2] end.
  match goal with H : bevB hbE = true |- _ => destruct (bevB_ok _ H) as [BEb Hst3b] end.
  match goal with H : bevB (t - 2) = true |- _ => destruct (bevB_ok _ H) as [BEa Hst3a] end.
  match goal with H : offAllB _ _ _ _ _ _ _ = true |- _ => rename H into HoA end.
  match goal with H : ovfB _ _ _ _ = true |- _ => rename H into HovA end.
  rename HC0 into Hp3.
  match goal with H : (2 <= k)%nat |- _ => rename H into Hk2 end.
  match goal with H : 0 <= gA0 |- _ => rename H into HgA end.
  match goal with H : 0 <= gB0 |- _ => rename H into HgB end.
  match goal with H : 0 <= mRE |- _ => rename H into HmR0 end.
  match goal with H : 0 <= mmemZ _ _ |- _ => rename H into Hmm0 end.
  match goal with H : 0 <= eBpF _ _ _ _ _ _ + _ |- _ => rename H into HeBp end.
  match goal with H : 5 <= aE |- _ => rename H into Ha5 end.
  match goal with H : NB <= _ |- _ => rename H into HNB end.
  match goal with H : NA <= _ |- _ => rename H into HNA end.
  destruct (reentE_val _ _ R2) as [Ee1 Es1]. subst e' st2.
  assert (Hp1 : (1 <= p)%nat) by lia.
  assert (HAffB : forall i, (i < k)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. exact (affL_ok p c gA0 gB0 Hp1 k O HL i ltac:(lia)). }
  pose proof (z_eq p c gA0 gB0 Hp1 HgA HgB HC k HAffB) as HZ.
  destruct (cstOK_ok p c Hp1 HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (EmR : mRe (S p) eE (6 * Lp p) = Z.to_nat mRE).
  { unfold mRe, mRE, mRzF. rewrite (phiONW2_fresh (S p)) by lia. rewrite (mReN_eq (S p) eE (6 * LpF p)) by lia.
    rewrite LpF_eq, LpN_nat6. reflexivity. }
  destruct (HZ k (le_n k)) as [Ek _].
  destruct (affOK_ok p c gA0 gB0 (k - 1)%nat (HAffB (k - 1)%nat ltac:(lia))) as ((_ & _ & _ & A4) & (B1' & B2' & B3' & _) & _).
  replace (S (k - 1)) with k in A4 by lia.
  destruct (HZ (k - 1)%nat ltac:(lia)) as [_ Ekb].
  assert (EstB : stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat mRE)) = eBpF p c k gA0 gB0 eE).
  { rewrite stepm_eq, Ekb, ECB. unfold eBpF, WB, muZ. fold mRE. lia. }
  pose proof (memo_prefixE p Hp3 KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB k Hk2 MA MB
                (GsF p c k gA0 gB0) eE GBE) as HE.
  cbv zeta in HE. unfold ReCfg, K1E, lin3e55_even.LA in HE. rewrite EmR in HE.
  assert (EL : ls (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) [2%nat; (3 + Z.to_nat mRE)%nat] =
               ls 0inf (K1Z ++ KAc ++ KA)).
  { unfold K1Z. rewrite <- ls_app', <- app_assoc. reflexivity. }
  unfold K1Z.
  specialize (HE ltac:(intros i Hi; destruct (HZ i ltac:(lia)) as [E1 _]; destruct (HZ (S i) ltac:(lia)) as [E2 _];
                        destruct (affOK_ok p c gA0 gB0 i (HAffB i Hi)) as ((A1 & A2 & A3 & A4') & _);
                        unfold mOK; rewrite <- eA_S, E1, E2, ETA, EUA; auto)).
  specialize (HE ltac:(rewrite EUA, Ek; unfold GsF; lia)).
  assert (HNB' : (Z.to_nat NB <= HB p gAn gBn 0)%nat).
  { unfold HB, mA.
    destruct (HZ 1%nat ltac:(clear - Hk2;lia)) as [E1 _].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & _ & A5 & _).
    pose proof (mmem_S (S p) (eA p gAn gBn 1)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5). rewrite E1. lia. }
  specialize (HE HNB').
  specialize (HE ltac:(intros i Hi; destruct (HZ i ltac:(clear - Hi Hk2;lia)) as [_ E1]; destruct (HZ (S i) ltac:(clear - Hi Hk2;lia)) as [_ E2];
                        destruct (affOK_ok p c gA0 gB0 i (HAffB i ltac:(clear - Hi Hk2;lia))) as (_ & (A1 & A2 & A3 & A4') & _);
                        unfold mOK; rewrite <- eB_S, E1, E2, ETB, EUB; auto)).
  specialize (HE ltac:(unfold mOK; rewrite EstB, Ekb, ETB, EUB; repeat split; try assumption; lia)).
  specialize (HE ltac:(rewrite EstB, EUB; unfold GBE, GBF; lia)).
  assert (HNA' : (Z.to_nat NA <= HA p gAn gBn 0)%nat).
  { unfold HA, mB. destruct (HZ O ltac:(lia)) as [_ E0].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & A5 & _).
    pose proof (mmem_S p (eB p gAn gBn 0)) as HM. rewrite E0, ECB in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * p + 3)) with (WB p) in HM. specialize (HM A5). rewrite E0. lia. }
  specialize (HE HNA').
  specialize (HE (N.to_nat t) e2E (st3E (t - 2)) (st3E hbE) st2E aE (Z.to_nat (gsE t)) G X HX ltac:(lia)).
  replace (N.of_nat (N.to_nat t - 2)) with (t - 2)%N in HE by lia.
  specialize (HE BEa).
  assert (EhM : N.of_nat (S (lin3s2_train.mmem (p - 1) e2E)) = hME).
  { unfold hME, hMzF. rewrite <- (mmemZ_eq (p - 1) e2E) by lia. clear - Hmm0;lia. }
  rewrite EhM, <- LpF_eq in HE. specialize (HE R2).
  pose proof (offOvf_ok M2 p _ _ _ G2E (FbT (t - 2)) HoA HovA) as HO.
  replace (M2 + p + 3)%nat with (2 * p + 5)%nat in HO by (clear; lia).
  change (gF M2 p G2E (FbT (t - 2))) with (gsE t) in HO. change (aF M2 p G2E) with aE in HO.
  unfold G2E at 1, G1F in HO. rewrite FbT_eq in HO. unfold Fb2F in HO.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HO.
  specialize (HE HO Ha5 BEb).
  rewrite !EL in HE.
  rewrite FbT_eq. unfold G2E, G1F, Fb2F. rewrite UoN_eq, lin3m2_rcfg.KdF_eq, !Z_N_nat.
  exact HE.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Theorem pre_childE (t : N) (G : nat) X : evC = true -> evT t = true -> chC = true -> roomE t = true -> Fin X ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4 /\
    15 * (Z.of_nat gf - UO (4 * p + 11) t1 (N.to_nat sf)) = 15 * Z.of_N t - tpE15 /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15E /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1Z ++ KAc ++ KA)) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros HC0 HT HCh HRm HX.
  pose proof (memo_stepE t G X HC0 HT HX) as R1.
  unfold chC in HCh. do 4 (apply andb_prop in HCh as [HCh ?]).
  unfold roomE in HRm. apply andb_prop in HRm as [HR1 HR2].
  apply Z.leb_le in HR1, HR2. rewrite lin3e16_chk.U16c_eq in HR1. change (Z.of_nat 4) with 4 in HR1.
  match goal with H : debB _ = true |- _ => rename H into Hdeb end.
  match goal with H : certWB _ _ _ _ _ _ _ _ _ _ = true |- _ => rename H into HCt end.
  match goal with H : (0 <=? YzL) = true |- _ => apply Z.leb_le in H; rename H into HY0 end.
  match goal with H : (7 <=? _)%N = true |- _ => apply N.leb_le in H; rename H into HF7 end.
  assert (EP : (M2 + p + 2 = 2 * p + 4)%nat) by lia.
  pose proof (off_childUN M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT hbE) (eq0 W) (eQ W) (es W) (ea1 W) (em W) (et2 W) (ek0c W) (ej W)
                (Z.to_nat (gsE t)) 0inf (K1Z ++ KAc ++ KA) (mk6 *> [S0]^^G *> X) HCh) as HC2.
  cbv zeta in HC2. rewrite EP in HC2. fold YzL in HC2.
  destruct (HC2 Hdeb HY0 HF7 HCt ltac:(lia) ltac:(lia)) as (sf & nf & gf & HsL & EU & EN & Egf & R2).
  replace (2 * (2 * p + 4) + 3)%nat with (4 * p + 11)%nat in * by lia.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat in * by lia.
  exists sf, nf, gf. split; [exact HsL|].
  assert (EU' : 15 * (UO (4 * p + 11) t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4).
  { rewrite EU. f_equal. lia. }
  split; [exact EU'|]. split; [|split].
  -
    unfold evT in HT. do 3 (apply andb_prop in HT as [HT ?]). apply N.leb_le in HT.
    match goal with H : bevB (t - 2) = true |- _ => destruct (bevB_ok _ H) as [BEa Hst3a] end.
    assert (Eg : Z.of_nat (Z.to_nat (gsE t)) = gsE t) by lia. rewrite Eg in Egf.
    unfold gsE, gF, FbT in Egf. rewrite Z2N.id in Egf by lia. rewrite (st3E_aff (t - 2)) in Egf.
    unfold tpE15. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4.
    set (UU := UO (4 * p + 11) t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4) in *.
    set (LF := lifeF M2 p G2E) in *. set (S0 := st3E 0) in *. set (KD := KdmE) in *.
    clearbody UU RR LF S0 KD. clear - Egf EU' HT. lia.
  - unfold N15E.
    set (UU := UO (4 * p + 11) t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4) in *.
    set (FFv := FF (2 * p + 4)) in *. set (ne := cntE M2 p G2E) in *.
    clearbody UU RR FFv ne. clear - EU' EN. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
End Chk.
End lin3e70_chk.

Module lin3e70_alg.
Import lin3b1_jump lin3d25_window lin3e16_child lin3e19_cert lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_seq lin3e55_off lin3e55_chk
 lin3e65_child lin3e70_child lin3e70_chk.
Local Open Scope Z_scope.
Definition cnC (M q : nat) (tb : bool) : Z :=
  if tb then 2 + Z.of_N (lin3s7_blk.cellsW (frW M)) + 4 + qKz (q - 1)
  else 2 + Z.of_N (lin3s7_blk.cellsW (frW M)) + 4 + Z.of_N (6 * LpF (q - 1) - 4) + 4 + qKz (q - 1 - 1).
Definition tbE (M : nat) (G : N) : bool := (T0F M G mod 4 =? 0).
Lemma cntE_G M q G : cntE M q G = Z.of_N G + cnC M q (tbE M G).
Proof. unfold cntE, cnC, tbE, tailF. cbv zeta. destruct (T0F M G mod 4 =? 0); cbn [tS tG tq]; lia. Qed.
Definition mCE (p : nat) : Z := mRzF p 0.
Lemma mRzF_lin p e : mRzF p e = mCE p - 15 * e.
Proof. unfold mCE, mRzF, mReN, cstepN. lia. Qed.
Definition LkE (p : nat) (c : cst) (tb : bool) : Z :=
  6 * (cnC (S (S p)) p tb + UoN (S (S p)) + Z.of_N (6 * LpF p) * 4 - 4 * lin3d39_inst.betaN (S p)
       - lin3s2_train.pw2 (S (S p)) + lin3d39_inst.cAN (S (S p)) + cUA c - UoN (S p) - WA p + cCA c + cUB c + mCE p + 1
       - UoN p - lin3m2_rcfg.KturnF (p - 1))
  - 6 * KdmE p + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 226
  - 3 * (cO (4 * p + 11) 0 + Z.of_nat (debc (2 * p + 4)) + (lin3e16_chk.U16c (2 * p + 4) 4 - 4)
         + Z.of_N (lin3s7_blk.cellsW (blkFast (S (S p) + p + 3) 0)) + Z.of_nat (lin3m3_ovf.cOvN (S (S p) + p + 3))).
Theorem lock_algE p c k gA0 gB0 : (1 <= k)%nat ->
  0 <= cUA c + zA p c gA0 gB0 k ->
  0 <= eBpF p c k gA0 gB0 (eE p c k gA0 gB0) + cUB c ->
  0 <= mmemZ (p - 1) (e2E p c k gA0 gB0) ->
  0 <= UoN (S (S p)) + st2E p c k gA0 gB0 ->
  5 <= aE p c k gA0 gB0 ->
  KdmE p <= st3E p c k gA0 gB0 (hbE p c k gA0 gB0) ->
  N15E p c k gA0 gB0 - tpE15 p c k gA0 gB0 = 5 * (LkE p c (tbE (S (S p)) (G2E p c k gA0 gB0)) + 6 * IZ c gA0 gB0).
Proof.
  intros Hk HG HB Hm HS Ha HK.
  destruct k as [|k']; [lia|].
  pose proof (cb_inv p c gA0 gB0 k') as EI. pose proof (zA_S p c gA0 gB0 k') as ES. unfold stA in ES. unfold IZ in *.
  set (kk := S k') in *.
  assert (E1 : eE p c kk gA0 gB0 = cUA c - UoN (S p) + zA p c gA0 gB0 kk).
  { unfold eE, GsF. rewrite Z2N.id by lia. lia. }
  assert (E2 : e2E p c kk gA0 gB0 = cUB c + eBpF p c kk gA0 gB0 (eE p c kk gA0 gB0) - UoN p - lin3m2_rcfg.KturnF (p - 1)).
  { unfold e2E, GBE, GBF. rewrite Z2N.id by lia. lia. }
  assert (E2b : eBpF p c kk gA0 gB0 (eE p c kk gA0 gB0) =
                4 * zB p c gA0 gB0 k' + (mCE p - 15 * eE p c kk gA0 gB0 + 1 - WB p) + cCB c).
  { unfold eBpF. rewrite mRzF_lin. unfold kk. replace (S k' - 1)%nat with k' by lia. reflexivity. }
  assert (E3 : Z.of_N (hME p c kk gA0 gB0) =
               lin3s2_train.pw2 (p - 1) - lin3d39_inst.cAN (p - 1) - 3 * e2E p c kk gA0 gB0).
  { unfold hME, hMzF. rewrite Z2N.id by lia. unfold mmemZ. lia. }
  assert (E4 : st2E p c kk gA0 gB0 = 4 * (4 * eE p c kk gA0 gB0 + Z.of_N (6 * LpF p) - lin3d39_inst.betaN (S p))
               + (Z.of_N (hME p c kk gA0 gB0) - lin3s2_train.pw2 (S (S p))) + lin3d39_inst.cAN (S (S p))).
  { reflexivity. }
  assert (E5 : Z.of_N (G2E p c kk gA0 gB0) = UoN (S (S p)) + st2E p c kk gA0 gB0).
  { unfold G2E, G1F. rewrite Z2N.id by lia. reflexivity. }
  assert (E6 : forall h, st3E p c kk gA0 gB0 h =
               4 * e2E p c kk gA0 gB0 + (Z.of_N h - lin3s2_train.pw2 (p - 1)) + lin3d39_inst.cAN (p - 1)).
  { intro h. reflexivity. }
  assert (E7 : Z.of_N (hbE p c kk gA0 gB0) = aE p c kk gA0 gB0 - 2) by (unfold hbE; lia).
  assert (E8 : Z.of_N (FbT p c kk gA0 gB0 (hbE p c kk gA0 gB0)) =
               st3E p c kk gA0 gB0 (hbE p c kk gA0 gB0) - KdmE p).
  { unfold FbT. rewrite Z2N.id by lia. reflexivity. }
  pose proof (cntE_G (S (S p)) p (G2E p c kk gA0 gB0)) as E9.
  assert (E10 : aE p c kk gA0 gB0 = EvEF (S (S p)) p (G2E p c kk gA0 gB0) + cntE (S (S p)) p (G2E p c kk gA0 gB0) - 4
                + 2 * Z.of_nat (S (S p) + p + 3) + 16).
  { unfold aE, aF, cntE. cbv zeta. lia. }
  unfold N15E, tpE15, LkE, lifeF.
  rewrite (E6 0%N), E8, (E6 (hbE p c kk gA0 gB0)), E7. change (Z.of_N 0) with 0.
  set (RR := UcR (2 * p + 4) (YzL p c kk gA0 gB0 - 8 * Z.of_nat p - 30) 4).
  set (tb := tbE (S (S p)) (G2E p c kk gA0 gB0)) in *. set (cn := cnC (S (S p)) p tb) in *.
  set (ev := EvEF (S (S p)) p (G2E p c kk gA0 gB0)) in *.
  set (ce := cntE (S (S p)) p (G2E p c kk gA0 gB0)) in *.
  set (ae := aE p c kk gA0 gB0) in *. set (g2 := Z.of_N (G2E p c kk gA0 gB0)) in *.
  set (s2 := st2E p c kk gA0 gB0) in *. set (hm := Z.of_N (hME p c kk gA0 gB0)) in *.
  set (e2 := e2E p c kk gA0 gB0) in *. set (e0 := eE p c kk gA0 gB0) in *.
  set (eb := eBpF p c kk gA0 gB0 e0) in *.
  set (za := zA p c gA0 gB0 kk) in *. set (zb := zB p c gA0 gB0 k') in *. set (za0 := zA p c gA0 gB0 k') in *.
  set (FFv := FF (2 * p + 4)). set (co := cO (4 * p + 11) 0).
  set (cb := lin3s7_blk.cellsW (blkFast (S (S p) + p + 3) 0)).
  set (L6 := Z.of_N (6 * LpF p)) in *.
  set (U2 := UoN (S (S p))) in *. set (U1 := UoN (S p)) in *. set (U0 := UoN p) in *.
  set (b1 := lin3d39_inst.betaN (S p)) in *. set (pm := lin3s2_train.pw2 (p - 1)) in *. set (cm := lin3d39_inst.cAN (p - 1)) in *.
  set (p2 := lin3s2_train.pw2 (S (S p))) in *. set (c2 := lin3d39_inst.cAN (S (S p))) in *.
  set (kt := lin3m2_rcfg.KturnF (p - 1)) in *. set (kd := KdmE p) in *. set (u16 := lin3e16_chk.U16c (2 * p + 4) 4) in *. set (mc := mCE p) in *.
  set (wa := WA p) in *. set (wb := WB p) in *.
  set (cov := lin3m3_ovf.cOvN (S (S p) + p + 3)).
  clearbody RR cn ev ce ae g2 s2 hm e2 e0 eb za zb za0 FFv co cb L6 U2 U1 U0 b1 pm cm p2 c2 kt kd mc wa wb cov u16.
  clear - EI ES E1 E2 E2b E3 E4 E5 E9 E10. lia.
Qed.
End lin3e70_alg.
