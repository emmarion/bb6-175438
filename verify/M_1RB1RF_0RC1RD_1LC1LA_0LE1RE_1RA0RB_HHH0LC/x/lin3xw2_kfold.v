From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e111_marg lin3d31_child lin3e106_cons lin3e136_gap lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep.
From L3 Require Import lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter.
From L3 Require Import lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold.
From L3 Require lin3f79_base.
From L3 Require Import lin3e51_blife lin3e51_vbf lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e107_frzv lin3e126_frz2 lin3e126_foldz lin3xw2_touch lin3xw2_wake lin3xw2_tail lin3xw2_fold.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN vfrzA.
(* lin3xw2_kfold: THE LADDER ON THE SIDE K1 (odd turns), as a fold of both words, small register at any level w <= p - 1, both head digits, both step relations (StepB).
   With d = bneedG p - g1 the missing room: rung w holds for 2 L_w <= d <= 8 L_w up to O(w).  w <= p - 2 is lin3xs8_ladfold (there StepM only); w = p - 1 (rest below 32 X^2) is new: the refrozen word is met on KE at residue 0.
   No level, no route, no register margin.  Not a statement that the machine never halts. *)
Definition fz2 (Hd : list nat) (q : nat) (Iv : Z) (X0 : N) : option sst :=
  match Hd with
  | [hd] => let m := (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q)%Z in
            if andb (andb (andb (Z.leb (Z.of_nat hd) 1) (Z.leb 0 (lval [hd] q Iv)))
                (Z.leb (m + 46) (4 * lval [hd] q Iv + 16 * p4 q * (1 - Z.of_nat hd)))) (Z.leb (m + 43) (Z.of_N X0))
            then (if Z.leb 0 (4 * Iv + 2 - (m + 40)) then Some (KE, [0%nat], S q, (4 * Iv + 2 - (Z.of_N X0 - 3))%Z)
                  else if Z.ltb (4 * Iv + 2) (-5 * (Z.of_nat q + 1)) then Some (KE, [1%nat], S q, (4 * Iv + 2 - (Z.of_N X0 - 3))%Z) else None)
            else None
  | _ => let m := (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q)%Z in
         if andb (andb (andb (Z.leb 1 (Z.of_nat q)) (Z.leb 8 (lval [] q Iv)))
             (Z.leb (m + 18) (4 * lval [] q Iv))) (Z.leb (m + 15) (Z.of_N X0))
         then Some (KE, [], S q, (4 * Iv + 2 - (Z.of_N X0 - 3))%Z) else None
  end.
Definition vfk (s : sst) (X0 : N) : option sst :=
  match s with (K1, Hd, q, Iv) => if Nat.even (bres Iv) then fz2 Hd q Iv X0 else None | _ => None end.
Theorem vfk_first s X0 Y Far Beh obj Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, Beh r = Mb *> r) -> (forall r, obj r = fzV Y (Far r)) ->
  (forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
    cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N.to_nat X0 - 3) *> Beh r)) ->
  length Mo <= length Mb + 16 * N.to_nat X0 + 1000 -> 3 <= N.to_nat X0 -> vfk s X0 = Some s1 -> First s obj (length Mo) Beh (length Mb) s1.
Proof.
 intros EO EB EZ WT Bd N3 HV W G HR. split.
 { destruct s as [[[k Hd] q] Iv]. unfold vfk in HV. destruct k; try discriminate HV.
   destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate].
   assert (BL : bres Iv < 4) by (unfold bres; lia).
   assert (B02 : bres Iv = 0 \/ bres Iv = 2).
   { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate CE|right; reflexivity|discriminate CE|lia]. }
   clear CE BL. pose proof HR as (Hne & LW & HH & HX). cbn [cfgS clS kT isV] in *. unfold fz2 in HV; cbv zeta in HV.
   assert (ER : Z.of_N X0 = Z.of_nat (N.to_nat X0)) by lia. set (N0 := N.to_nat X0) in *. rewrite ER in *.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  - destruct B02 as [CO|CO].
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g0_law_nilN N0 Y Far Beh WT X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (N0 - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (N0 - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             obj Beh Mo Mb EO EB).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. rewrite EZ. apply RL.
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_nilN N0 Y Far Beh WT X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (N0 - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (N0 - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             obj Beh Mo Mb EO EB).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. rewrite EZ. apply RL.
  - destruct B02 as [CO|CO].
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g0_law_hdN N0 Y Far Beh WT hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (N0 - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (N0 - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             obj Beh Mo Mb EO EB).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. rewrite EZ. apply RL.
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_hdN N0 Y Far Beh WT hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (N0 - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (N0 - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             obj Beh Mo Mb EO EB).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. rewrite EZ. apply RL.
 }
 { clear WT EO EB EZ. destruct s as [[[k Hd] q] Iv]. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   unfold vfk in HV. destruct k; try discriminate HV. destruct (Nat.even (bres Iv)); [|discriminate].
   pose proof (low_iv Hd q Iv HH) as LO. unfold fz2 in HV; cbv zeta in HV.
   Local Opaque lval mk2Z.
   brk HV; props; getS HV s1; fin2 HH q.
   Local Transparent lval mk2Z.
 }
Qed.
Definition kN (p w : nat) (g1 : N) : N := if Nat.eqb (S w) p then ladX p w g1 else (6 * LpN (p - 1))%N.
Definition kM (p w : nat) (g1 : N) : list N := if Nat.eqb (S w) p then [] else hsL w (p - 2 - w) ++ [ladX p w g1].
Definition kB (p w : nat) (g1 : N) : bool :=
  let e := ladE p w g1 in let L := LpN w in let qz := N.of_nat w in
  (Nat.leb 2 w && Nat.leb (S w) p && N.leb (bneedG p) (g1 + 8 * L) && N.leb (N.of_nat (polyL w) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 4) 3)%bool.
Lemma kB_ok p w g1 : kB p w g1 = true ->
  (2 <= w /\ S w <= p) /\ bandE w (N.to_nat (ladE p w g1)) /\ (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N.
Proof.
  unfold kB. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply Nat.leb_le in H4. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N) by (unfold ladE; lia).
  split; [exact (conj H H4)|]. split; [|exact E]. unfold bandE. pose proof (LpN_eq w) as EL. generalize dependent (ladE p w g1). intros e. intros.
  assert (E4 : N.to_nat e mod 4 = 3) by (change 4 with (N.to_nat 4) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL w). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma kY_eq p w g1 : kB p w g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN w) - 2 * Z.of_N (ladE p w g1) - 20)%Z /\
  Z.to_nat (gapYn w (p + 1) (N.to_nat (ladE p w g1))) = N.to_nat (ladY p w g1).
Proof.
  intro H. destruct (kB_ok p w g1 H) as ((Hw & Hp) & (B1 & B2 & B3) & _). destruct (deep_L w (p - w)) as (l3 & L1 & L2). replace (w + (p - w)) with p in * by lia.
  pose proof (cwx_fzcl w ltac:(lia)) as C. pose proof (frz_room0 w) as R.
  assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
  pose proof (Lp_ge5 w ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq w) as E2.
  split; [lia|]. unfold gapYn, ladY, ladR, bnE. lia.
Qed.
Lemma k_behind p w g1 g r : kB p w g1 = true ->
  lnxt w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) (p - 1 - w) r = tailO (kM p w g1) w (ladY p w g1) (p + 1) g r.
Proof.
  intro CB. destruct (kB_ok p w g1 CB) as ((Hw & Hp) & _). destruct (kY_eq p w g1 CB) as (_ & EY). unfold kM.
  destruct (Nat.eqb (S w) p) eqn:E.
  - apply Nat.eqb_eq in E. replace (p - 1 - w) with 0 by lia. cbn [lnxt]. unfold lend, tailO. cbn [List.map trainR]. rewrite EY. reflexivity.
  - apply Nat.eqb_neq in E. replace (p - 1 - w) with (S (p - 2 - w)) by lia. cbn [lnxt]. rewrite lbeh_train. unfold tailO.
    rewrite List.map_app, lin3d31_child.trainR_app. cbn [List.map trainR]. unfold tbeh. rewrite EY.
    replace (N.to_nat (ladX p w g1)) with (3 * N.to_nat (ladE p w g1) + 20) by (unfold ladX; lia). reflexivity.
Qed.
Definition vk1 (s : sst) (p w : nat) (g1 g2 : N) : option sst :=
  if (kB p w g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vfk s (kN p w g1) with None => None | Some a => vtl a (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1)) end
  else None.
Theorem k_first s p w g1 g2 a : kB p w g1 = true -> (bnE (p + 1) <= g2)%N -> vfk s (kN p w g1) = Some a ->
  First s (ladO p g1 g2) (ladL p g1 g2) (tailO (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1))) (tailC (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1))) a.
Proof.
  intros CB CG HV. destruct (kB_ok p w g1 CB) as ((Hw & Hp) & HE & Eg). destruct (kY_eq p w g1 CB) as (PY & _).
  set (g := (g2 - bnE (p + 1))%N).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + N.to_nat g) by (unfold g, bnE in *; lia).
  destruct (tailO_list (kM p w g1) w (ladY p w g1) (p + 1) g) as (Mb & EB & LB).
  set (Mo := fzBL p (N.to_nat g1) ++ fzBL (p + 1) (N.to_nat g2)).
  assert (EO : forall r, ladO p g1 g2 r = Mo *> r) by (intro r; unfold ladO, Mo; rewrite Str_app_assoc, <- !fzB_L; reflexivity).
  assert (LO : ladL p g1 g2 = length Mo) by (unfold ladL, Mo; rewrite length_app; reflexivity).
  rewrite LO, <- LB. destruct (deep_L w (p - 1 - w)) as (l3 & L1 & L2). replace (w + (p - 1 - w)) with (p - 1) in L1 by lia.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  assert (HN : N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9).
  { pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
    pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. unfold clO in BD. rewrite <- EY in BD. cbn [rl rtl] in BD.
    pose proof (lin3e51_blife.Lp_ge (p - 1)). unfold bneedG. rewrite LpF_eq, LpN_eq. cbn [rl rtl]. lia. }
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  pose proof (LpN_eq w) as Zw. pose proof (LpN_eq (p - 1)) as Zp. pose proof (Lp_ge5 (p - 1) ltac:(lia)) as H5.
  assert (EX : N.to_nat (kN p w g1) = 3 * N.to_nat (ladE p w g1) + 20 /\ p - 1 - w = 0 \/ N.to_nat (kN p w g1) = 6 * Lp (p - 1) /\ 1 <= p - 1 - w).
  { unfold kN. destruct (Nat.eqb (S w) p) eqn:E; [left; apply Nat.eqb_eq in E|right; apply Nat.eqb_neq in E]; [unfold ladX; lia|lia]. }
  apply (vfk_first s (kN p w g1) Y (fun r => [S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)) _ _ Mo Mb a EO EB); [| | |lia|exact HV].
  - intro r. unfold ladO, fzB, fzV. rewrite EF. reflexivity.
  - intros D K3 l n r HS. rewrite <- (k_behind p w g1 g r CB). rewrite G2. destruct EX as [(-> & I0)|(-> & I1)].
    + rewrite I0. cbn [lnxt]. replace (3 * N.to_nat (ladE p w g1) + 20 - 3) with (3 * N.to_nat (ladE p w g1) + 17) by lia.
      assert (Ep : p - 1 = w) by lia. rewrite Ep in *.
      apply (touch3 w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) Y Hw HE ltac:(lia) EY (N.to_nat g1)); [lia|exact HS].
    + set (i := p - 2 - w). assert (Ei : p - 1 - w = S i) by (unfold i; lia). rewrite Ei. cbn [lnxt].
      assert (E2 : S (w + i) = p - 1) by (unfold i; lia). rewrite <- E2.
      apply (wake_touchL w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) Hw HE i Y ltac:(lia) ltac:(rewrite E2; exact EY) (N.to_nat g1)); [|exact HS].
      assert (EL : Lp (p - 1) = 4 * Lp (w + i) + 1) by (rewrite <- E2; reflexivity).
      rewrite E2. pose proof (grow_i w Hw i) as GI. unfold E. clear - Eg HN Zw EL GI E2 Ei. lia.
  - unfold Mo. rewrite length_app, G2, (word_cells (p + 1) (N.to_nat g) ltac:(lia)), LB. unfold tailC.
    pose proof (frz_room0 w) as F2. pose proof (LpN_eq (p + 1)) as Z2.
    assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
    assert (BD : rl (T1 :: fzr p) <= 9 * p + 13).
    { pose proof (clO_le p (2 * Lp p - 1)) as BD. unfold clO in BD. rewrite <- fzr_eq in BD. cbn [rl rtl] in *. lia. }
    assert (PB : 9 * w + 13 <= N.to_nat (ladE p w g1)).
    { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * w + 8 <= mf w) by (unfold mf; nia). lia. }
    destruct HE as (_ & HE & _). pose proof (lin3e51_blife.Lp_ge (p - 1)) as LG.
    unfold ladY, ladR, bnE in *. unfold fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *.
    generalize dependent (ladE p w g1). intros e. intros. generalize dependent (N.to_nat (kN p w g1)). intros.
    clear EB EO HV CB EY EF. clear LO LB. clearbody g. destruct EX as [(EX & I0)|(EX & I0)]; [assert (l3 = 0) by (replace (p - 1) with w in L1 by lia; lia)|]; lia.
Qed.
Theorem k_motion s p w g1 g2 t : vk1 s p w g1 g2 = Some t -> StepB s (ladO p g1 g2) (ladL p g1 g2) t.
Proof.
  unfold vk1. intro H.
  destruct (kB p w g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vfk s _) as [a|] eqn:E1; [|discriminate].
  pose proof (k_first s p w g1 g2 a CB CG E1) as F1.
  pose proof (first_join _ _ _ _ _ _ _ F1 (vtl_okL _ _ _ _ _ _ _ H)) as SL.
  destruct (vtl_split _ _ _ _ _ _ _ H) as (u & v & S1 & RK & E6 & E7).
  split; [|exact SL]. split; [exact (lin3f79_base.StepOKL_weak _ _ _ _ SL)|]. intro A.
  assert (U : valid u).
  { destruct A as (W & G & R). destruct (F1 W G R) as (R1 & _). destruct (R1 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _).
    destruct (S1 W1 G1 HR1 0inf 0 0inf) as (W2 & G2 & n2 & HR2 & _). exists W2, G2. exact HR2. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (end_rank _ _ _ _ E7) as T7.
  assert (WK : rank s <= rank a /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vfk in E1. destruct k; try discriminate E1.
    destruct (Nat.even (bres I)); [|discriminate]. unfold fz2 in E1; cbv zeta in E1. split.
    - destruct hd as [|x [|y hd]]; price_branches E1.
    - destruct hd as [|x [|y hd]]; lower_cases E1. }
  destruct WK as (WK & FL). destruct (kB_ok p w g1 CB) as ((Hw & Hp) & HE & Eg).
  assert (WP : (Z.of_nat (ladL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (cell_rate p) as C1. pose proof (cell_rate (p + 1)) as C2.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (lin3e106_cons.rl_fz p) as HF.
    assert (Hg1 : N.to_nat g1 <= 8 * Lp p + 4 * p + 12).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq w). pose proof (LpN_eq (p - 1)). unfold bneedG in Eg. rewrite LpF_eq in Eg.
      assert (Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
      generalize dependent (ladE p w g1). intros. lia. }
    unfold ladL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) E7) WP).
Qed.
