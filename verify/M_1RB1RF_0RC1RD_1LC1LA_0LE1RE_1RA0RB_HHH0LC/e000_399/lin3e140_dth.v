From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e116_reach lin3e136_gap lin3e50_btrain lin3e51_wake lin3s3_vdesc lin3w_wipe.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d38_level0 lin3e23_body.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e9_unit lin3e95_odd lin3e95_even lin3e95_end lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3e107_cfold lin3e137_emp.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  12 * Z.of_nat q <= Ew Z -> (12 * q <= N.to_nat G)%nat ->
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
  intros Hq HZ HL H1 Hh HK HV HG Iv Hg.
  assert (HR : lin3e93_sweep.Rep (lin3e93_sweep.KE, [h], q, Iv) Z G).
  { unfold lin3e93_sweep.Rep. split; [intro E0; subst Z; cbn in HL; lia|]. split; [exact HL|].
    split; [cbn [hok]; apply Nat.leb_le; exact Hh|].
    unfold Eh, Iv. rewrite HL, lin3e93_sweep.p4_eq. cbn [hv]. lia. }
  assert (HLv : 12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * lin3e93_sweep.p4 (S q)) by (unfold Iv; lia).
  destruct (lin3e136_gap.death_E h q Iv Z G Hq HR HLv HG Hg (ls 0inf (K ++ lin3d24_leftend.KA)) (N.to_nat n) r) as (X & R1 & EX).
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
Definition ZL (m : nat) (Fb1 : N) : list ps := if Nat.even m then ZfO (S m) (seqL m) Fb1 else ZfE (seqL m) (FbStop m Fb1).
Definition hL (m : nat) : nat := if Nat.even m then 1%nat else 0%nat.
Definition nsL (m : nat) (Fb1 : N) : N := match specL m Fb1 with Some ((_, _, n), _) => n | None => 0%N end.
Definition a2L (m : nat) (Fb1 : N) : Z :=
  Z.of_N (nsL m Fb1) + Z.of_nat (lin3e107_cfold.cl lin3e93_sweep.KE [hL m] (ZL m Fb1)) + Ew (ZL m Fb1)
  + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) - 4 * Z.of_nat (qS m) - 5.
Definition needL (m : nat) (Fb1 : N) : Z :=
  Ew (ZL m Fb1) + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 8.
Lemma specL_form m Fb1 :
  specL m Fb1 = Some ((FO (qS m) tE, lin3e9_unit.stOf (qS m) (lin3e116_reach.hbOfh (hL m)) (idx (ZL m Fb1)), nsL m Fb1), 4%N) /\
  okG (ZL m Fb1) /\ (1 <= idx (ZL m Fb1))%N /\ length (ZL m Fb1) = qS m.
Proof.
  unfold nsL, ZL, hL, qS, specL. destruct (Nat.even m) eqn:Em.
  - destruct (spec_seq_odd m Em Fb1) as (E & H1 & H2 & H3 & _). rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    destruct (spec_seq_even m Ho (FbStop m Fb1) (FbStop_real m Fb1 Em)) as (E & H1 & H2 & H3 & _).
    replace (S (S (lp (seqL m))) + lp (seqL m) + 3)%nat with (2 * lp (seqL m) + 5)%nat in E by lia.
    rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
Qed.
Lemma LbotL_pin m Fb1 : LbotL m Fb1 = ls 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA).
Proof. unfold LbotL. destruct (Nat.even m) eqn:Em; [exact (lin3e91_sweep.leftO m Em)|exact (lin3e91_sweep.leftE m _ Em)]. Qed.
