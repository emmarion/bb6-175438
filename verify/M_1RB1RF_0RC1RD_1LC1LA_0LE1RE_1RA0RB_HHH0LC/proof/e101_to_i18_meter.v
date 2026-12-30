(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d27_to_d36_late
 e0_to_e0_fastphi e101_to_e106_link e131_to_f79_base e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e22_to_e57_ev
 e25_to_e67_next e33_to_e108_tow e35_to_e702_origin e50_to_e54_e3end e50_to_e87_run e51_to_e107_sweep e56_to_e71_step e56_to_e84_odd e61_to_e112_gap
 e63_to_e72_lev e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e76_ev e74_to_e96_ind e77_to_e95_spec e77_to_e98_inst e93_to_e191_boundary
 e94_to_e109_gh e98_to_e106_ev e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e109_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e101_land.
Import lin3t_round lin3k_phi lin3b1_jump lin3e17_word lin3d18_frame lin3d18_late lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc
 lin3e101_hand lin3e16_child lin3e16_turn lin3e65_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma land_unique P Lam s1 s2 : s1 <= 2 * Lp P -> s2 <= 2 * Lp P -> 1 <= s1 -> 1 <= s2 ->
  UO P t1 s1 = Lam -> UO P t1 (s1 - 1) = (Lam - 4)%Z -> UO P t1 s2 = Lam -> UO P t1 (s2 - 1) = (Lam - 4)%Z -> s1 = s2.
Proof.
  intros H1 H2 P1 P2 A1 B1 A2 B2.
  destruct (Nat.lt_trichotomy s1 s2) as [H|[H|H]]; [|exact H|].
  - pose proof (lin3d18_late.UO_mono P s1 (s2 - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (lin3d18_late.UO_mono P s2 (s1 - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma LandOK_of P Lam s0 : 1 <= s0 <= 2 * Lp P -> UO P t1 s0 = Lam -> UO P t1 (s0 - 1) = (Lam - 4)%Z -> NF (blkS P s0) -> LandOK P Lam.
Proof.
  intros H0 A B HN s' Hs' A' B'. rewrite (land_unique P Lam s' s0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A' B' A B). exact HN.
Qed.
Lemma UO_word P hb w : okG w -> length w = P -> (1 <= idx w)%N ->
  N.to_nat (stOf P hb (idx w)) <= 2 * Lp P /\ 1 <= N.to_nat (stOf P hb (idx w)) /\
  UO P t1 (N.to_nat (stOf P hb (idx w))) = (Ev w + Kc (FO P t1) (regN hb) + 1 + cO P 0)%Z /\
  blkS P (N.to_nat (stOf P hb (idx w))) = w.
Proof.
  intros HG HL H1. destruct (okG_blk w HG) as (_ & Hlt & Hb). rewrite HL in Hlt, Hb.
  destruct (stOf_spec P hb (idx w) Hlt H1) as (_ & _ & _ & Hm). pose proof (LpN_eq P) as EL.
  assert (Hle : N.to_nat (stOf P hb (idx w)) <= 2 * Lp P) by lia.
  assert (Hrh : hbS P (N.to_nat (stOf P hb (idx w))) = hb /\ rhoS P (N.to_nat (stOf P hb (idx w))) = idx w).
  { unfold rhoS, hbS. rewrite N2Nat.id. unfold stOf, offR. cbn [isOdd levF]. destruct hb; cbn [regN N.eqb Pos.eqb].
    - destruct (N.ltb_spec (LpN P) (idx w + (LpN P + 1))); [split; [reflexivity|lia]|lia].
    - destruct (N.ltb_spec (LpN P) (idx w + 1)); [lia|split; [reflexivity|lia]]. }
  split; [exact Hle|]. split; [unfold stOf; lia|]. split.
  - rewrite (UO_psi P _ Hle), N2Nat.id. pose proof (psi_t1 P (stOf P hb (idx w))) as E1.
    pose proof (stOf_psi_G P hb w HG HL H1) as E2. lia.
  - unfold blkS. rewrite (proj2 Hrh). exact Hb.
Qed.
Lemma cost4 P s : 1 <= P -> 1 <= s <= 2 * Lp P -> NF (blkS P s) -> snd (rnd (blkS P s)) = true ->
  UO P t1 (s - 1) = (UO P t1 s - 4)%Z.
Proof.
  intros HP Hs HN He.
  destruct (lin3d18_frame.UO_step P t1 s (or_intror eq_refl) Hs) as (c & Ec & _ & R).
  rewrite (phiO_blkS P s HP ltac:(lia) HN) in R.
  pose proof (bridge [hdd (hbS P s)] (blkS P s) t1 (hdd_le _) (or_intror eq_refl)) as B.
  change (2 :: hdd (hbS P s) :: dg (blkS P s) ++ [0]) with (2 :: [hdd (hbS P s)] ++ dg (blkS P s) ++ [0]) in R.
  rewrite B in R. destruct (rnd (blkS P s)) as [[w' cc] e]. cbn [snd] in He. subst e.
  assert (E4 : c = 4) by congruence. lia.
Qed.
Theorem LandOK_word P hb X Lam : 1 <= P -> okG X -> (1 <= idx X)%N -> NF X -> length X = P -> snd (rnd X) = true ->
  (Ev X + Kc (FO P t1) (regN hb) + 1 + cO P 0)%Z = Lam -> LandOK P Lam.
Proof.
  intros HP HG H1 HN HL He EL.
  destruct (UO_word P hb X HG HL H1) as (Hle & Hge & EU & EB).
  set (s0 := N.to_nat (stOf P hb (idx X))) in *. rewrite EL in EU.
  assert (HN0 : NF (blkS P s0)) by (rewrite EB; exact HN).
  assert (E4 : UO P t1 (s0 - 1) = (Lam - 4)%Z).
  { rewrite (cost4 P s0 HP ltac:(lia) HN0 ltac:(rewrite EB; exact He)). lia. }
  exact (LandOK_of P Lam s0 ltac:(lia) EU E4 HN0).
Qed.
End lin3e101_land.

Module lin3e122_dig.
Import lin3t_round lin3k_phi lin3b1_jump lin3e17_law lin3e17_any lin3d18_frame lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc
 lin3e101_hand lin3e101_land lin3e16_child.
Local Open Scope Z_scope.
Lemma Kc_hb P hb : Kc (FO P t1) (regN hb) = (if hb then 4 ^ Z.of_nat (S P) else 0) - 4 * Z.of_nat P - 10.
Proof.
  unfold Kc, offR, baseF. cbn [isOdd levF]. pose proof (lin3e17_law.LpN_Z P) as EL.
  destruct hb; cbn [regN N.eqb Pos.eqb tlen tc length]; lia.
Qed.
Lemma rnd_NF X : forall c, NF X -> snd (rndc c X) = true.
Proof.
  induction X as [|x v IH]; intros c H; [reflexivity|]. inversion H as [|? ? Hx Hv]; subst.
  specialize (IH c Hv). cbn [rndc]. destruct (rndc c v) as [[w'' c'] e]. cbn [snd] in IH. subst e.
  destruct x; cbn [nfz] in Hx; try discriminate; reflexivity.
Qed.
Definition TL (P : nat) (hb : bool) (Lam : Z) : Z := Lam - Kc (FO P t1) (regN hb) - 1 - cO P 0.
Theorem LandOK_clear P Lam hb : (1 <= P)%nat ->
  let T := TL P hb Lam in
  0 <= T < 4 ^ Z.of_nat (S P) -> T mod 4 = 0 ->
  lin3e78_old.clearWord (Z.to_N T) P -> LandOK P Lam.
Proof.
  intros HP T HT H4 W. set (X := lowW (Z.to_N T) P).
  pose proof (NF_lowW (Z.to_N T) P) as HN. fold X in HN.
  assert (HL : length X = P) by apply lowW_length.
  assert (E : Z.of_N (Tv X) = T).
  { pose proof (f_equal Z.of_N (Tv_lowW (Z.to_N T) P)) as V.
    rewrite N2Z.inj_add, !N2Z.inj_mod, Z2N.id, lin3e72_word.p4_NZ in V by lia.
    change (Z.of_N 4) with 4 in V. rewrite H4, (Z.mod_small _ _ HT) in V.
    fold X in V. lia. }
  assert (HG : okG X).
  { apply okW_okG, lin3e78_old.clear_ok; [exact HN|]. rewrite HL. rewrite <- E, N2Z.id in W. exact W. }
  assert (Hne : X <> []) by (intro E0; rewrite E0 in HL; cbn in HL; lia).
  assert (H1 : (1 <= idx X)%N).
  { unfold idx. rewrite (fex_NF X HN). pose proof (lin3e19_head.valW_NF_pos X HN Hne). lia. }
  apply (LandOK_word P hb X Lam HP HG H1 HN HL (rnd_NF X true HN)).
  rewrite (lin3e17_abs.Ev_NF X HN), E. unfold T, TL. lia.
Qed.
End lin3e122_dig.

Module lin3e116_reach.
Import lin3s7_blk lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word lin3e9_unit lin3e17_word.
Definition hbOfh (h : nat) : bool := Nat.eqb h 0.
Lemma hdd_hbOfh h : h <= 1 -> hdd (hbOfh h) = h.
Proof. destruct h as [|[|h]]; cbn; intros; lia. Qed.
Lemma regP_phiO q h Z : okG Z -> length Z = q -> (1 <= idx Z)%N -> h <= 1 ->
  regP [h] Z = enc (phiO q (N.to_nat (stOf q (hbOfh h) (idx Z)))) /\ (stOf q (hbOfh h) (idx Z) <= 2 * LpN q)%N.
Proof.
  intros HZ HL H1 Hh. destruct (okG_blk Z HZ) as (_ & Hlt & _). rewrite HL in Hlt.
  destruct (reg_phi q (hbOfh h) Z HZ HL H1) as [E _]. destruct (phiFN_O q (stOf q (hbOfh h) (idx Z))) as [E2 _].
  rewrite E2 in E. split.
  - rewrite E. unfold reg, regP. rewrite (hdd_hbOfh h Hh). reflexivity.
  - exact (proj2 (proj2 (proj2 (stOf_spec q (hbOfh h) (idx Z) Hlt H1)))).
Qed.
End lin3e116_reach.

Module lin3e137_emp.
Import lin3e16_turn lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e35_size lin3e33_trunc lin3e94_reg lin3e94_trunc lin3e94_end lin3r_rules
 lin3r_round lin3k_phi lin3b2_rle lin3d31_child lin3e35_kap lin3e35_cst lin3e55_off lin3e72_ind lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e29_chain lin3e21_res lin3e77_end lin3e9_inv lin3e77_real lin3e96_ind lin3e50_sweep.
Local Open Scope Z_scope.
Theorem end2_gen PE wJ s K' cnt st c l Ktop W0 r0 Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  stk (dg wJ) = s :: K' -> specSt PE wJ cnt = Some (st, c) ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat c) *> Z ->
  lin3w_wipe.CHr (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])%nat) Ktop W0 r0 -[tm]->* rden st l Z.
Proof.
  intros HK HW Hs HS HZ.
  rewrite app_assoc, (spec_toks s K' (dg wJ) Hs).
  pose proof (toks_walk l (N.to_nat cnt) (1 :: dg wJ ++ [0; 0])%nat Ktop W0 r0 HK HW ltac:(discriminate)) as R4.
  cbn [inc_head] in R4. rewrite HZ in R4.
  eapply evstep_trans; [exact R4|]. exact (specSt_ok PE wJ cnt st c l Z HS).
Qed.
Theorem end2_odd m0 l st cs Ktop W0 r0 Z :
  specO m0 l = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LOd m0 l) Ktop W0 r0 -[tm]->* rden st (LbotO l) Z.
Proof.
  intros HS HK HW HZ. unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotO l) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LOd, firstToks. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3e35_kap.P0K.
Theorem end2_even l st cs Ktop W0 r0 Z :
  specE l = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LE l) Ktop W0 r0 -[tm]->* rden st (LbotE l) Z.
Proof.
  intros HS HK HW HZ. unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotE l) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LE, toksF. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3e35_kap.P0K.
Definition LbotL (m : nat) : side := if Nat.even m then LbotO (seqL m) else LbotE (seqL m).
End lin3e137_emp.

Module lin3e140_dth.
Import lin3s7_blk Znumtheory Zpow_facts lin3e106_link lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d38_level0 lin3e23_body
 lin3e56_memo lin3e72_ind lin3e9_unit lin3e95_odd lin3e95_even lin3e95_end lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind
 lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3e107_cfold lin3e137_emp.
Local Open Scope Z_scope.
Lemma spec_cfgK q h Z n l r : okG Z -> length Z = q -> (1 <= idx Z)%N -> (h <= 1)%nat ->
  lin3e50_sweep.rden (FO q tE, lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z), n) l r
  = lin3e93_sweep.cfgK lin3e93_sweep.KE [h] Z l (N.to_nat n) r.
Proof.
  intros HZ HL H1 Hh. destruct (lin3e116_reach.regP_phiO q h Z HZ HL H1 Hh) as [E _].
  rewrite lin3e136_gap.cfgK_P by discriminate. cbn [lin3e93_sweep.kT]. rewrite E.
  unfold lin3e50_sweep.rden.
  destruct (lin3e9_unit.phiFN_O q (lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z))) as [E2 _].
  change (fst (phiFN (FO q tE) ?s)) with (fst (phiFN (FO q t1) s)).
  rewrite E2. reflexivity.
Qed.
Theorem death_pinch q h Z n G K r : (2 <= q)%nat -> okG Z -> length Z = q -> (1 <= idx Z)%N -> (h <= 1)%nat ->
  Forall (le 2%nat) K ->
  12 * Z.of_nat q <= Ew Z ->
  let Iv := Ew Z - Z.of_nat h * lin3e93_sweep.p4 (S q) - Z.of_N G in
  0 <= lin3e136_gap.gdead q Iv ->
  exists X : nat, (2 <= X)%nat /\
    Z.of_nat X = Z.of_nat (N.to_nat n + lin3e107_cfold.cl lin3e93_sweep.KE [h] Z) + Ew Z + (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3 /\
    lin3e50_sweep.rden (FO q tE, lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z), n) (ls 0inf (K ++ lin3d24_leftend.KA))
      ([S0]^^(N.to_nat G) *> r) -[tm]->+
    Barr0 (retS K ([S0]^^(X - 2) *> mk6 *> [S0]^^(6 * Lp (q - 1)) *>
                   trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))).
Proof.
  intros Hq HZ HL H1 Hh HK HV Iv Hg.
  assert (HR : lin3e93_sweep.Rep (lin3e93_sweep.KE, [h], q, Iv) Z G).
  { unfold lin3e93_sweep.Rep. split; [intro E0; subst Z; cbn in HL; lia|]. split; [exact HL|].
    split; [cbn [hok]; apply Nat.leb_le; exact Hh|].
    unfold Eh, Iv. rewrite HL, lin3e93_sweep.p4_eq. cbn [hv]. lia. }
  assert (HLv : 12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * lin3e93_sweep.p4 (S q)) by (unfold Iv; lia).
  destruct (lin3e136_gap.death lin3e93_sweep.KE h q Iv Z G Hq HR HLv Hg (ls 0inf (K ++ lin3d24_leftend.KA)) (N.to_nat n) r) as (X & R1 & EX).
  cbn [lin3e136_gap.tofs] in EX. apply progress_evstep in R1.
  assert (EX' : Z.of_nat X = Z.of_nat (N.to_nat n + lin3e107_cfold.cl lin3e93_sweep.KE [h] Z) + Ew Z + (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3) by (unfold Iv in EX; lia).
  assert (HX2 : (2 <= X)%nat) by (pose proof (lin3e93_sweep.p4_eq (S q)) as EP; assert (HP4 : 0 < 4 ^ Z.of_nat (S q)) by (apply Z.pow_pos_nonneg; lia);
      assert (0 <= (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)) by (rewrite EP; nia); lia).
  exists X. split; [exact HX2|]. split; [exact EX'|].
  rewrite (spec_cfgK q h Z n _ _ HZ HL H1 Hh).
  eapply evstep_progress_trans; [exact R1|].
  pose proof (lin3e23_body.ret_run ([2%nat; X] ++ K) (repeat Tp (S (6 * Lp (q - 1))))
     (trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))
     ltac:(constructor; [lia|constructor; [exact HX2|exact HK]]) eq_refl) as R2.
  rewrite lin3e23_body.rs_tl0_rep, lin3e23_body.retS_app in R2. cbn [retS] in R2.
  unfold lin3w_wipe.CHr in R2.
  replace (([2%nat; X] ++ K) ++ lin3d24_leftend.KA) with ([2%nat; X] ++ (K ++ lin3d24_leftend.KA)) in R2 by (rewrite app_assoc; reflexivity).
  rewrite lin3s3_vdesc.ls_app4 in R2.
  pose proof (rs_repP (S (6 * Lp (q - 1))) [] (trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))) as ER.
  rewrite app_nil_r in ER. rewrite ER in R2.
  exact R2.
Qed.
Definition qS (m : nat) : nat := (2 * lp (seqL m) + 5)%nat.
Definition ZL (m : nat) : list ps := if Nat.even m then ZfO (S m) (seqL m) else ZfE (seqL m).
Definition hL (m : nat) : nat := if Nat.even m then 1%nat else 0%nat.
Definition nsL (m : nat) : N := match specL m with Some ((_, _, n), _) => n | None => 0%N end.
Definition a2L (m : nat) : Z :=
  Z.of_N (nsL m) + Z.of_nat (lin3e107_cfold.cl lin3e93_sweep.KE [hL m] (ZL m)) + Ew (ZL m)
  + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) - 4 * Z.of_nat (qS m) - 5.
Definition needL (m : nat) : Z :=
  Ew (ZL m) + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 8.
Lemma specL_form m :
  specL m = Some ((FO (qS m) tE, lin3e9_unit.stOf (qS m) (lin3e116_reach.hbOfh (hL m)) (idx (ZL m)), nsL m), 4%N) /\
  okG (ZL m) /\ (1 <= idx (ZL m))%N /\ length (ZL m) = qS m.
Proof.
  unfold nsL, ZL, hL, qS, specL. destruct (Nat.even m) eqn:Em.
  - destruct (spec_seq_odd m Em) as (E & H1 & H2 & H3 & _). rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    destruct (spec_seq_even m Ho) as (E & H1 & H2 & H3 & _).
    replace (S (S (lp (seqL m))) + lp (seqL m) + 3)%nat with (2 * lp (seqL m) + 5)%nat in E by lia.
    rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
Qed.
Lemma LbotL_pin m : LbotL m = ls 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA).
Proof. unfold LbotL. destruct (Nat.even m) eqn:Em; [exact (lin3e91_sweep.leftO m Em)|exact (lin3e91_sweep.leftE m Em)]. Qed.
End lin3e140_dth.

Module lin3e140_val.
Import Znumtheory Zpow_facts lin3e106_link lin3k_phi lin3e65_const lin3e65_lock lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step lin3e72_ind
 lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e95_odd lin3e95_even lin3e17_any lin3e98_real
 lin3e72_join lin3e76_num lin3e96_ind lin3e93_sweep lin3e140_dth.
Local Open Scope Z_scope.
Theorem valL m : 12 * Z.of_nat (qS m) <= Ew (ZL m).
Proof.
  unfold qS, ZL. destruct (Nat.even m) eqn:Em.
  - exact (proj1 (wake_odd_law (S m) (seqL m) ltac:(lia) ltac:(rewrite Nat.odd_succ; exact Em) (memo_seq_closed m))).
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    exact (proj1 (wake_even_law (S m) (seqL m) (proj1 (n_ev m Ho)) (proj2 (n_ev m Ho)) (memo_seq_closed m))).
Qed.
Theorem needL_ub m : needL m <= 2 * 4 ^ Z.of_nat (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 4.
Proof.
  unfold needL. destruct (specL_form m) as (_ & _ & _ & HL).
  pose proof (Ew_ub (ZL m)) as HU. rewrite HL in HU. rewrite lin3e93_sweep.p4_eq.
  assert ((1 - Z.of_nat (hL m)) * 4 ^ Z.of_nat (S (qS m)) <= 4 ^ Z.of_nat (S (qS m))) by nia.
  lia.
Qed.
End lin3e140_val.

Module lin3e196_num.
Import lin3k_phi lin3b1_jump lin3e16_child lin3e65_const lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e84_seq lin3e76_num
 lin3e95_end lin3e96_ind lin3e106_ev lin3e106_link lin3e136_gap lin3e140_dth lin3e82_step lin3e82_word lin3e93_sweep lin3e17_any
 lin3e72_join.
Local Open Scope Z_scope.
Definition sizeC m := (4 * lp (seqL m) + 11)%nat.
Definition scale m := FF (2 * lp (seqL m) + 4).
Definition landing m := tAS m - eAz (S (S m)) - a2L m - 2
                            - 4 ^ Z.of_nat (S (sizeC m)) - 3 * Z.of_nat (sizeC m) - 3.
Lemma scale_square m : 4 ^ Z.of_nat (S (sizeC m)) = scale m ^ 2.
Proof. unfold scale, FF, sizeC. rewrite <- Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma scale_q m : 4 ^ Z.of_nat (S (qS m)) = scale m.
Proof. unfold scale, FF, qS. f_equal. lia. Qed.
Section Even.
Variable m : nat.
Hypothesis Ho : Nat.odd m = true.
Local Notation l := (seqL m).
Local Notation F := (scale m).
Lemma a2_even_form :
  a2L m = KspE (S m) l + 2 * Z.of_nat (qS m) + 6 + Ew (ZL m) + F.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (ksp_even (S m) l Hm He (memo_seq_closed m)) as EK.
  destruct (spec_seq_even m Ho) as (ES & _ & _ & EL & _).
  unfold a2L. rewrite lin3e93_sweep.p4_eq, scale_q.
  unfold ZL, hL, nsL, specL. rewrite E, ES.
  rewrite cl_P by (try discriminate; reflexivity). rewrite EL.
  change (hc [0%nat]) with 3%nat. change (tlen (kT KE)) with 0%nat.
  change (1 - Z.of_nat 0) with 1. rewrite Z.mul_1_l. unfold qS.
  lia.
Qed.
Lemma a2_even_bound : 0 <= a2L m <= 3 * F /\ a2L m mod 4 = 0.
Proof.
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR.
  pose proof (KspE_bounds (S m) l Hm He HR) as K.
  pose proof (ClE_cap (S m) l Hm He HR) as C. unfold ClE, aL in C. fold (scale m) in C.
  assert (F4 : F mod 4 = 0) by (unfold scale; rewrite lin3e69_step.FF_P4; clear; lia).
  destruct (specL_form m) as (_ & _ & _ & EL).
  pose proof (Ew_ub (ZL m)) as V. rewrite EL, scale_q in V.
  destruct (Ew_4 (ZL m)) as [v Ev]. pose proof (lin3e140_val.valL m) as V0.
  rewrite a2_even_form. unfold qS in *. lia.
Qed.
End Even.
Theorem both_tA m :
  4 * scale m ^ 2 + 100 * scale m <= 3 * tAS m <= 5 * scale m ^ 2 - 100 * scale m.
Proof.
  destruct (memo_seq_closed m) as (_ & HN & HL & _). unfold tAS. destruct (Nat.even m) eqn:E.
  - exact (proj2 (lin3e69_step.price_odd (S m) (seqL m) ltac:(lia) HN HL)).
  - destruct (n_ev m ltac:(unfold Nat.odd; rewrite E; reflexivity)) as [Hm He].
    exact (proj2 (price_even (S m) (seqL m) Hm He HN HL)).
Qed.
Theorem landing_bound m : Nat.odd m = true ->
  100 * Z.of_nat (sizeC m) + 100 <= scale m /\
  scale m <= landing m /\ landing m mod 4 = 0 /\
  scale m ^ 2 <= 3 * landing m <= 2 * scale m ^ 2.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & _ & _ & _ & _ & _ & Q0 & _ & FQ & _).
  fold (scale m) in FQ. destruct (a2_even_bound m Ho) as [B R].
  pose proof (both_tA m) as T.
  assert (M : tAS m mod 4 = 3) by (rewrite (tAS_oddm m E); exact (tA_mod4 (S m) (seqL m) Hm He HR)).
  assert (FM : scale m ^ 2 mod 4 = 0) by (rewrite FQ, Z.pow_2_r; clear; lia).
  unfold landing. rewrite scale_square. unfold sizeC, eAz. rewrite aL_S. lia.
Qed.
End lin3e196_num.

Module lin3e196_root.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body
 lin3e56_memo lin3e67_step lin3e72_ind lin3e72_climb lin3e84_seq lin3e101_root lin3e140_val lin3e140_dth.
Local Open Scope Z_scope.
Definition ChildAt (m : nat) (X : side) (s : Q * tape) :=
  let P := S (lp (seqL (S m))) in
  exists sf nf gf, (sf <= 2 * Lp P)%nat /\
    UO P lin3t_round.t1 sf - Z.of_nat gf = tAS m - eAz (S (S m)) - a2L m - 2 /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS m /\
    s -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf (enc (phiO P sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> X).
Theorem pinch_child m X : Nat.odd m = true -> Fin X ->
  ChildAt m X (Barr0 (retS (map N.to_nat (pinchK m))
     ([S0]^^(Z.to_nat (a2L m)) *> mk6 *> X))).
Proof.
  intros H HX. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  assert (F : FF (2 * lp (seqL m) + 4) <= a2L m).
  { pose proof (valL m) as V. unfold a2L, hL, FF. rewrite E, lin3e93_sweep.p4_eq.
    change (1 - Z.of_nat 0) with 1. rewrite Z.mul_1_l.
    replace (2 * lp (seqL m) + 4 + 2)%nat with (S (qS m)) by (unfold qS; lia).
    unfold qS in *. lia. }
  assert (AP : 0 <= a2L m) by (eapply Z.le_trans; [|exact F]; apply Z.pow_nonneg; lia).
  destruct (child_short m (Z.to_N (a2L m)) O X E ltac:(lia) HX) as (sf & nf & gf & B & C & D & R).
  rewrite Z_N_nat in R. exists sf,nf,gf. split; [exact B|]. split; [lia|]. split; assumption.
Qed.
End lin3e196_root.

Module lin3e196_contact.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3e16_child lin3s7_blk lin3e15_psi
 lin3e69_seq lin3e56_memo lin3e72_ind lin3e72_join lin3e65_child lin3e84_seq lin3e69_lci lin3e9_unit lin3e17_any lin3e82_word lin3e93_sweep
 lin3e101_land lin3e116_reach lin3e122_dig lin3e136_gap lin3e196_num lin3e196_root.
Local Open Scope Z_scope.
Lemma c_zero m : cO (sizeC m) 0 = 7 * Z.of_nat (sizeC m) + 12.
Proof.
  pose proof (memo_seq_closed m) as (_ & HN & HL & _).
  destruct (stats (S m) _ (lev_p (S m) (seqL m) ltac:(lia) HN HL)) as (_ & _ & _ & EK & _).
  rewrite cO0_k. unfold k1, sizeC. rewrite EK. lia.
Qed.
Lemma upper_region P sf : (sf <= 2 * Lp P)%nat ->
  4 ^ Z.of_nat (S P) + 3 + cO P 0 <= UO P t1 sf ->
  exists W, okG W /\ length W = P /\ (1 <= idx W)%N /\
    N.to_nat (stOf P true (idx W)) = sf.
Proof.
  intros Hs H.
  rewrite UO_psi, psiO_cells in H by exact Hs.
  pose proof (lin3e17_law.LpN_Z P) as L. rewrite LpN_eq in L.
  assert (Hc : 0 <= cO P (N.of_nat sf)) by (unfold cO; lia).
  set (r := (N.of_nat sf - LpN P - 1)%N).
  assert (Hr : (1 <= r < LpN P)%N) by (unfold r; rewrite LpN_eq; lia).
  exists (blkN P r). split; [apply blk_okG; lia|]. split; [apply blkN_length|].
  rewrite idx_blkN by lia. split; [lia|].
  change (N.to_nat (r + (LpN P + 1)) = sf). unfold r.
  rewrite LpN_eq. lia.
Qed.
Definition initialC m : sst := (K1, [0%nat], sizeC m, landing m).
Theorem child_rep m X s : Nat.odd m = true -> ChildAt m X s ->
  exists W n G, Rep (initialC m) W G /\ okG W /\
    Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m /\
    s -[tm]->+ cfgS (initialC m) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
        n ([S0]^^(N.to_nat G) *> mk6 *> X).
Proof.
  intros H (sf & nf & gf & S1 & U & C & R).
  assert (EP : S (lp (seqL (S m))) = sizeC m) by (unfold sizeC; rewrite lp_S; lia).
  rewrite EP in S1, U, R.
  destruct (landing_bound m H) as (F & I & _).
  unfold landing in I. pose proof (c_zero m) as E.
  destruct (upper_region _ sf S1 ltac:(lia)) as (W & HG & HL & HW & ES).
  destruct (UO_word _ true W HG HL HW) as (_ & _ & EU & _). rewrite ES, Kc_hb, E in EU.
  exists W,nf,(N.of_nat gf). split.
  - unfold initialC, Rep. split.
    + intro D. rewrite D in HL. unfold sizeC in HL. cbn [length] in HL. lia.
    + split; [exact HL|]. split; [reflexivity|].
      unfold Eh, landing. cbn [hv]. rewrite <- Ew_Ev, HL. lia.
  - split; [exact HG|]. split; [lia|].
    unfold initialC, cfgS. rewrite cfgK_P by discriminate. cbn [kT].
    destruct (regP_phiO _ 0 _ HG HL HW ltac:(lia)) as [ER _].
    change (hbOfh 0) with true in ER. rewrite ER, ES, Nat2N.id. exact R.
Qed.
End lin3e196_contact.

Module lin3e137_end.
Import Znumtheory Zpow_facts lin3e109_num lin3e72_ind lin3e36_resK lin3e72_join lin3e96_ind.
Local Open Scope Z_scope.
Lemma fitsL m : fitsK (S m + 2) (nnL m) /\ (4 <= nnL m)%nat.
Proof.
  pose proof (memo_seq_closed m) as HR. unfold nnL. destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E).
    pose proof (lin3e109_num.ro_basic (S m) (seqL m) ltac:(lia) Ho HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
  - assert (He : Nat.even (S m) = true) by (rewrite Nat.even_succ; unfold Nat.odd; rewrite E; reflexivity).
    assert (Hm : (2 <= S m)%nat) by (destruct m; [discriminate E|lia]).
    pose proof (lin3e109_num.re_basic (S m) (seqL m) Hm He HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
Qed.
End lin3e137_end.

Module lin3e140_gap.
Import lin3e16_turn Znumtheory Zpow_facts lin3k_phi lin3e16_child lin3e35_kap lin3e35_cst lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e21_res lin3e95_end lin3e72_join lin3e96_ind lin3e93_sweep lin3b1_jump lin3e137_end lin3e140_dth lin3e140_val.
Local Open Scope Z_scope.
Lemma pow2_lin n : (40 <= n)%nat -> 1000000000 * Z.of_nat n <= 2 ^ Z.of_nat n.
Proof.
  induction 1 as [|n Hn IH]; [vm_compute; discriminate|].
  replace (Z.of_nat (S n)) with (Z.succ (Z.of_nat n)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma gap_num (W WW F x g kc kp c1 l P0 Lq A B : Z) :
  F = 4 * WW -> 1000000000 * W <= WW -> 1000000000 * (P0 + 1) <= W -> 487 <= P0 -> P0 = 23 * l + 4 ->
  6 * P0 <= kc -> kc <= 7 * P0 + 15 -> kp = 3 * kc - 12 * (P0 + 1) - 28 ->
  c1 = 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc) ->
  3 * x = 2 * g + kc + 2 * P0 + 2 -> 0 <= g -> 16 * g <= WW -> 3 * Lq + 1 = F ->
  A = 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140 ->
  B = - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700 ->
  1000 <= A <= 50 * F /\ 0 <= B <= 100 * F /\ 1000000 * (P0 + 1) <= F /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof. intros. lia. Qed.
(* the size of the final gap; gapL below, lin3e196_room.train_room and lin3e456_cap.gap_cap read it off *)
Theorem gap_form m : let ka := (S m + 2)%nat in let P0 := Z.of_nat (P0K ka) in let Lq := Z.of_nat (Lp (S (P0K ka))) in exists F A B,
  qS m = (P0K ka + 2)%nat /\ L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) = F * A + B /\
  4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * F /\ 3 * Lq + 1 = F /\
  1000 <= A <= 50 * F /\ 0 <= B <= 100 * F /\ 1000000 * (P0 + 1) <= F /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof.
  intros ka.
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
  assert (HF1 : fitsK ka (nnL m - 1)) by (split; lia).
  destruct (last_chunk_nums ka (nnL m - 1) Hk HF1) as [E3 _]. cbv zeta in E3.
  set (x := Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) in *.
  set (i := (i0K ka + (nnL m - 1))%nat) in *.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HN HL) as EP. fold ka in EP.
  assert (Eq : qS m = (P0K ka + 2)%nat) by (unfold qS; lia).
  pose proof (lin3e35_cst.P0_ge ka Hk) as HP0.
  pose proof (lin3e35_hcr.c1Z_K ka Hk (kcK ka)) as Ec1.
  pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as ElK.
  pose proof (lin3e35_hcr.pow4_L (S (P0K ka))) as EL4. rewrite LpN_eq, nat_N_Z in EL4.
  set (W := 2 ^ Z.of_nat (PbK ka)) in *.
  assert (EF : FF (P0K ka) = 4 * (W * W)).
  { unfold FF, W, PbK. replace (Z.of_nat (P0K ka + 2)) with (1 + Z.of_nat (S (P0K ka))) by lia.
    rewrite Z.pow_add_r by lia. change (4 ^ 1) with 4. f_equal.
    change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by (first [clear - HP0 ka; lia | clear; lia | lia]). rewrite <- Z.pow_add_r by (clear - HP0 ka; lia). f_equal. lia. }
  assert (EF4 : 4 ^ Z.of_nat (S (S (P0K ka))) = FF (P0K ka)) by (unfold FF; f_equal; lia).
  assert (E4q : 4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * FF (P0K ka)).
  { unfold FF. replace (Z.of_nat (S (P0K ka + 2))) with (Z.succ (Z.of_nat (P0K ka + 2))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (HW9 : 1000000000 * (Z.of_nat (P0K ka) + 1) <= W).
  { pose proof (pow2_lin (PbK ka) ltac:(unfold PbK; (clear - HP0 ka;lia))) as H. unfold PbK in *. fold W in H. lia. }
  assert (HWW : 1000000000 * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; (clear - EP H4 HP0 HW9 W ka; lia)).
  assert (Hka : Z.of_nat ka < 4 ^ Z.of_nat ka) by (apply Z.pow_gt_lin_r; (first [clear - Hk ka; lia | clear; lia | lia])).
  assert (EP0 : Z.of_nat (P0K ka) = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; (clear - ka; lia)).
  assert (Hkc : 6 * Z.of_nat (P0K ka) <= kcK ka /\ kcK ka <= 7 * Z.of_nat (P0K ka) + 15).
  { unfold kcK. pose proof (Nat.Div0.div_le_upper_bound (ka - 3) 2 ka ltac:(clear - H4 HP0 ka;lia)).
    pose proof (Nat.Div0.div_le_upper_bound ka 2 ka ltac:(lia)). destruct (Nat.odd ka); (first [clear - EP EP0 ElK H H0 H4 HP0 Hka ka; lia | clear - EP EP0 ElK H H4 HP0 Hka ka; lia | clear - EP EP0 ElK H0 H4 HP0 Hka ka; lia | lia]). }
  set (g := Z.of_N (GK ka i)) in *.
  assert (Hg16 : 16 * g <= W * W).
  { pose proof (GK_room (S m) (seqL m) ltac:(clear; lia) HN HL i 2) as R.
    specialize (R ltac:(unfold PbK in HF; unfold i, ka in *; clear - H4 EP HF; lia)).
    pose proof (WK_real (S m) (seqL m) ltac:(clear; lia) HN HL) as EW.
    rewrite N2Z.inj_pow, nat_N_Z in EW. change (Z.of_N 2) with 2 in EW.
    change (4 ^ Z.of_nat 2) with 16 in R. fold ka W in EW. fold ka g in R.
    rewrite EW. clear - R. lia. }
  rewrite Ec1. fold W.
  set (F := FF (P0K ka)) in *. set (P0 := Z.of_nat (P0K ka)) in *. set (l := Z.of_N (lK ka)) in *. set (kc := kcK ka) in *.
  set (c1 := 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc)) in *.
  set (kp := kpZ (P0K ka) kc) in *.
  set (A := 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140).
  set (B := - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700).
  assert (ELAB : L30 (P0K ka) c1 kp kc x = F * A + B).
  { unfold L30, PO30, CD15. fold F P0. unfold A, B. ring. }
  assert (Ekp : kp = 3 * kc - 12 * (P0 + 1) - 28) by (unfold kp, kpZ, P0; lia).
  exists F, A, B. split; [exact Eq|]. split; [exact ELAB|]. split; [exact E4q|].
  assert (E3L : 3 * Z.of_nat (Lp (S (P0K ka))) + 1 = F) by (clear - EF4 EL4 F H4 HP0 ka;lia). split; [exact E3L|].
  exact (gap_num W (W * W) F x g kc kp c1 l P0 _ A B EF HWW HW9 ltac:(unfold P0; (clear - HP0 ka;lia)) EP0
              (proj1 Hkc) (proj2 Hkc) Ekp eq_refl ltac:(unfold P0; (clear - E3 H4 HP0 P0 g ka kc x;lia)) ltac:(unfold g; lia) Hg16 E3L eq_refl eq_refl).
Qed.
Theorem gapL m (X0 : N) :
  let ka := (S m + 2)%nat in
  30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                           (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) ->
  needL m + 12 * Z.of_nat (qS m) <= Z.of_N X0 - 6.
Proof.
  intros ka EL. destruct (gap_form m) as (F & A & B & Eq & E & E4 & E3 & HA & HB & HP & HN). fold ka in Eq, E, E4, E3, HP, HN.
  pose proof (needL_ub m) as HU. rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia. rewrite E4 in HU. rewrite E in EL.
  pose proof (Z.mul_le_mono_nonneg_l 1000 A F ltac:(lia) (proj1 HA)). lia.
Qed.
Definition gd2L (m : nat) : Z :=
  let ka := (S m + 2)%nat in
  L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) / 30 - needL m.
End lin3e140_gap.

Module lin3e196_room.
Import lin3e35_kap lin3e36_res lin3e140_dth lin3e140_val lin3e16_turn lin3e140_gap.
Local Open Scope Z_scope.
Theorem train_room m : 128 * Z.of_nat (qS m) + 128 <= gd2L m.
Proof.
  unfold gd2L. cbv zeta. set (ka := (S m + 2)%nat). destruct (gap_form m) as (F & A & B & Eq & E & E4 & E3 & HA & HB & HP & HN). fold ka in Eq, E, E4, E3, HP, HN.
  pose proof (needL_ub m) as HU. rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia. rewrite E4 in HU. rewrite E.
  pose proof (Z.mul_le_mono_nonneg_l 1000 A F ltac:(lia) (proj1 HA)). lia.
Qed.
End lin3e196_room.

Module lin3e196_train.
Import lin3s7_blk lin3r_rules lin3r_round lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_sweepv lin3e93_sweep lin3e84_seq lin3e107_sweep lin3e107_cfold
 lin3e9_unit lin3e17_val lin3d24_leftend lin3e56_memo lin3e72_ind lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_num lin3e196_room lin3e196_contact.
Local Open Scope Z_scope.
Definition shortP m := (2 * lp (seqL m) + 3)%nat.
Definition dead m := OT (dtsN (S (S (shortP m)))) (Z.to_N (gd2L m)).
Definition sweptI m :=
  64 * trv (S (shortP m)) (I1of (landing m) (shortP m)) + 152 - gd2L m.
Definition sweptC m : sst :=
  (KV, [0%nat], (3 + (S (shortP m) + S (sizeC m)))%nat, sweptI m).
Lemma train_even m : Nat.odd m = true ->
  StepOKC (initialC m) (fun r => objsV [dead m] r) (olen1 (dead m)) (sweptC m).
Proof.
  intro H. destruct (landing_bound m H) as (M & I & R & _).
  pose proof (train_room m) as HG.
  assert (Q : qS m = S (S (shortP m))) by (unfold shortP, qS; lia).
  assert (P : sizeC m = (2*qS m+1)%nat) by (unfold sizeC,qS; lia).
  assert (F : scale m = 4 * 4 ^ Z.of_nat (S (S (shortP m)))).
  { rewrite <- scale_q, <- Q, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  assert (D : 4 ^ Z.of_nat (S (S (shortP m))) = 4 * 4 ^ Z.of_nat (S (shortP m))).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  apply lin3f79_base.vobj_ok. unfold initialC, dead, sweptC, sweptI.
  pose proof (absorb_T (sizeC m) (landing m) (landing m)
    (shortP m) (Z.to_N (gd2L m))) as A.
  rewrite Z2N.id in A by lia. apply A.
  - assert (B:bres (landing m)=O)
      by (unfold bres;rewrite Z_mod_zero_opp_full by exact R;reflexivity).
    unfold vmk,lval,I1of. rewrite B,sixLz. cbn [hv].
    match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. f_equal. f_equal. ring.
  - unfold I1of. rewrite p4_eq. lia.
  - lia.
Qed.
Import lin3e67_step lin3e136_gap.
Definition budget m := eAz (S (S m)) + a2L m + 7 * Z.of_nat (sizeC m) + 9.
Lemma entry_total m W n G :
  Rep (initialC m) W G -> okG W ->
  Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m ->
  Z.of_nat (n + clS (initialC m) W + N.to_nat G) = budget m.
Proof.
  intros (_ & HL & _ & EI) HG E.
  pose proof (idx3 W (proj1 (okG_blk W HG))) as EV.
  rewrite Ew_Ev, HL in EV.
  change (stOf (sizeC m) true (idx W)) with (idx W + (LpN (sizeC m) + 1))%N in E.
  pose proof (lin3e17_law.LpN_Z (sizeC m)) as L.
  unfold initialC, clS. rewrite cl_P by (try discriminate; reflexivity).
  change (hc [0%nat]) with 3%nat. change (tlen (kT K1)) with 1%nat.
  unfold Eh, landing in EI. change (hv [0%nat]) with 0 in EI.
  unfold budget. lia.
Qed.
Definition Swept m X s := exists W G n, Rep (sweptC m) W G /\
  Z.of_nat (n + clS (sweptC m) W + N.to_nat G) =
      budget m + Z.of_nat (olen1 (dead m)) /\
  s -[tm]->+ cfgS (sweptC m) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
                  n ([S0]^^(N.to_nat G) *> X).
End lin3e196_train.

Module lin3i08_pass.
(* the bound on the cells passed that a pinch state starts with *)
Import lin3e107_cfold lin3e196_train.
Local Open Scope nat_scope.
Definition startMeter m : Z :=
 (budget m+Z.of_nat (olen1 (dead m)))%Z.
End lin3i08_pass.

Module lin3e138_carry.
Import lin3e17_any.
Local Open Scope nat_scope.
Lemma Ew_lb w : (- (4 ^ Z.of_nat (S (length w)) - 4) <= 3 * Ew w)%Z.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
End lin3e138_carry.

Module lin3e456_cap.
Import lin3e36_res lin3e140_dth lin3e16_turn lin3e140_gap lin3e196_num lin3e138_carry lin3e93_sweep.
Local Open Scope Z_scope.
Lemma need_floor m : -scale m <= needL m.
Proof.
 destruct (specL_form m) as (_ & _ & _ & E).
 pose proof (Ew_lb (ZL m)) as D. rewrite E,scale_q in D.
 unfold needL,hL. rewrite p4_eq,scale_q. assert (0<=scale m) by (rewrite <-scale_q;apply Z.pow_nonneg;lia).
 destruct (Nat.even m); lia.
Qed.
Theorem gap_cap m : gd2L m <= scale m ^ 2.
Proof.
  unfold gd2L. cbv zeta. set (ka := (S m + 2)%nat). destruct (gap_form m) as (F & A & B & Eq & E & E4 & _ & HA & HB & HP & _). fold ka in Eq, E, E4, HP.
  pose proof (need_floor m) as D. rewrite <-scale_q,Eq,E4 in *. rewrite E.
  pose proof (Z.mul_le_mono_nonneg_l A (50*F) F ltac:(lia) (proj2 HA)) as HFA. pose proof (Z.mul_le_mono_nonneg_l 1000 F F ltac:(lia) ltac:(lia)) as HFF.
  clear -HFA HFF D HB HP. replace ((4*F)^2) with (16*(F*F)) by ring. replace (F*(50*F)) with (50*(F*F)) in HFA by ring. lia.
Qed.
End lin3e456_cap.

Module lin3i18_meter.
Import lin3e16_child lin3e17_val lin3e65_const lin3e56_memo lin3e67_step lin3e72_ind lin3e107_cfold lin3e140_gap lin3e196_num.
Local Open Scope Z_scope.
Lemma train_length q : Z.of_nat (lin3e107_cfold.tlenN (lin3e17_val.dtsN q)) <= 4 * 4 ^ Z.of_nat q - 4.
Proof.
  induction q as [|q IH]; [cbn; lia|].
  rewrite lin3e116_abs.dtsN_S. cbn [lin3e107_cfold.tlenN].
  rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z q) as L.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat q) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem start_parts m : Nat.odd m = true -> lin3i08_pass.startMeter m <= 48 * scale m ^ 3 + 37 * scale m.
Proof.
  intro Ho. destruct (a2_even_bound m Ho) as [A2 _]. destruct (landing_bound m Ho) as (S100 & _ & _).
  pose proof (lin3e196_room.train_room m) as GR.
  pose proof (train_length (S (S (lin3e196_train.shortP m)))) as TL.
  assert (F16 : scale m = 16 * 4 ^ Z.of_nat (S (lin3e196_train.shortP m))).
  { unfold scale, FF, lin3e196_train.shortP.
    replace (Z.of_nat (2 * lp (seqL m) + 4 + 2)) with (2 + Z.of_nat (S (2 * lp (seqL m) + 3))) by (clear;lia).
    rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite (Nat2Z.inj_succ (S _)), Z.pow_succ_r in TL by lia.
  pose proof (lin3e456_cap.gap_cap m) as GC.
  assert (AP : 0 <= aL (S (S m))) by (unfold aL; lia).
  unfold lin3i08_pass.startMeter, lin3e196_train.budget, lin3e196_train.dead, eAz. cbn [olen1].
  set (g := lin3e140_gap.gd2L m) in *. set (n := tlenN _) in *. set (F := scale m) in *. set (u := 4 ^ Z.of_nat (S (lin3e196_train.shortP m))) in *.
  assert (UP : 0 < u) by (unfold u; apply Z.pow_pos_nonneg; lia).
  rewrite !Nat2Z.inj_add, N_nat_Z, Z2N.id by (clear - GR; lia). change (Z.of_nat 10) with 10. change (Z.of_nat 14) with 14.
  assert (F2 : F ^ 2 <= F ^ 3) by (apply Z.pow_le_mono_r; clear - F16 UP; lia).
  set (f2 := F ^ 2) in *. set (f3 := F ^ 3) in *. clearbody g n f2 f3 u F. lia.
Qed.
Theorem start_cap m : Nat.odd m = true ->
  lin3i08_pass.startMeter m <= 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21).
Proof.
  intro Ho. refine (Z.le_trans _ _ _ (start_parts m Ho) _).
  destruct (lin3e196_num.landing_bound m Ho) as (S100 & _ & _).
  assert (E : 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21) = 64 * scale m ^ 3).
  { unfold scale, FF. rewrite <- Z.pow_mul_r by lia. change 64 with (4 ^ 3). rewrite <- Z.pow_add_r by lia.
    f_equal. lia. }
  rewrite E.
  set (F := scale m) in *. clearbody F.
  assert (X : 37 * F <= F * F * F) by nia.
  replace (F ^ 3) with (F * F * F) by ring. lia.
Qed.
End lin3i18_meter.
