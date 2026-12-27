(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d20_to_d39_inst d28_to_d44_partial
 d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step e22_aend_to_aend e22_to_e55_even e48_to_e88_norm e50_to_e87_run e56_to_e57_ev e86_to_e90_vfin.
From L3 Require lin3e35_kap lin3e51_wakef.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e54_wakez.
Import lin3k_phi.
Local Open Scope N_scope.
Fixpoint trn0 (fuel : nat) (X : list ps) (j : N) : option (list ps * list ps * N) :=
  match rndc false X with
  | (w1, false, true) => Some (X, w1, j)
  | (X', false, false) => match fuel with O => None | S f => trn0 f X' (j + 1) end
  | _ => None
  end.
End lin3e54_wakez.

Module lin3e58_eb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e15_cross lin3e48_abse lin3e49_te
 lin3e50_sweep lin3e51_wakef lin3e54_wakez.
Local Open Scope nat_scope.
Section EB.
Definition winx (x : ps) : option (ps * ps * nat) :=
  match x with pD => Some (pC, pC, 0) | pB => Some (pA, pC, 0) | pC => Some (pB, pD, 4) | _ => None end.
End EB.
Definition cOvn (Pb : nat) : nat := if snd (rnd (blk Pb 0)) then 4 else 0.
Lemma cOvn_spec Pb : roundT (enc (phiE Pb 0)) t1 = Some (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0]), t1, cOvn Pb).
Proof.
  destruct (rnd_blk Pb 0 (Lp_pos Pb)) as [e He].
  pose proof (bridge [] (blk Pb 0) t1 (Forall_nil _) (or_intror eq_refl)) as HB. rewrite He in HB. cbn [app] in HB.
  unfold cOvn. rewrite He. cbn [snd]. unfold phiE. exact HB.
Qed.
Lemma wov_fzB p r : 1 <= p ->
  [S1;S1;S1;S1;S1;S1;S1] *> rs (enc (dg (blk (S p) (Lp (S p) - 1)) ++ [0])) r = fzB p r.
Proof.
  intro Hp. unfold fzB. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
  unfold phiO in E.
  replace (2 * Lp p - 1 =? 0) with false in E by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false in E by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) in E by lia.
  cbn [enc dt repeat app] in E. injection E as E.
  cbn [Lp]. rewrite (lin3k_phi.blkS_A p (4 * Lp p + 1 - 1)) by lia.
  replace (4 * Lp p + 1 - 1 - 3 * Lp p - 2) with (Lp p - 2) by lia.
  cbn [dg pdig app enc dt repeat]. rewrite E. reflexivity.
Qed.
Local Open Scope N_scope.
Definition cOvN (Pb : nat) : N := if snd (rnd (blkFast Pb 0)) then 4 else 0.
Lemma cOvN_eq Pb : cOvN Pb = N.of_nat (cOvn Pb).
Proof.
  unfold cOvN, cOvn. rewrite blkFast_eq. change 0 with (N.of_nat 0). rewrite blkN_eq.
  destruct (snd (rnd (blk Pb 0))); reflexivity.
Qed.
Theorem ovf1 Pb rho l K n g r : (1 <= Pb)%nat -> rho < LpN (S Pb) ->
  cfgR (ls l K) (N.to_nat n) (enc (fst (phiFN (FE (S Pb) t1) rho)))
       (tc t1 *> [S0]^^(N.to_nat (usedFN (FE (S Pb) t1) rho rho + cOvN (S Pb) + g)) *> r) -[tm]->+
  CHr l K (repeat Tp (N.to_nat (3 * rho + n + 4))) (fzB Pb ([S1] *> [S0]^^(N.to_nat g) *> r)).
Proof.
  intros Hp Hr. set (F := FE (S Pb) t1).
  assert (HF : famOK F) by (right; reflexivity).
  destruct (phi_jump_N F rho rho (usedFN F rho rho + cOvN (S Pb) + g) (ls l K) (N.to_nat n) r HF
              ltac:(cbn [maxSN F]; lia) ltac:(lia) ltac:(lia)) as (t & _ & Rj).
  replace (rho - rho) with (N.of_nat 0) in Rj by lia. rewrite phiFN_eq in Rj. cbn [phiF fst snd] in Rj.
  replace (usedFN F rho rho + cOvN (S Pb) + g - usedFN F rho rho) with (cOvN (S Pb) + g) in Rj by lia.
  eapply evstep_progress_trans; [exact (without_counter _ _ _ _ Rj)|].
  rewrite cOvN_eq. replace (N.to_nat (N.of_nat (cOvn (S Pb)) + g)) with (cOvn (S Pb) + N.to_nat g)%nat by lia.
  rewrite lpow_add, Str_app_assoc.
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ (ls l K) (3 * N.to_nat rho + N.to_nat n)%nat _ (cOvn_spec (S Pb)))|].
  change (enc (3 :: dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat) with (Tp :: Tp :: T1 :: enc (dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat).
  rewrite cfgR_is_cfgr_w.
  pose proof (lin3w_episodes.ovf_pp_wipe l K (3 + (3 * N.to_nat rho + N.to_nat n))%nat
                (enc (dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat) (tc t1 *> [S0]^^(N.to_nat g) *> r)) as R.
  rewrite (wov_fzB Pb _ Hp) in R.
  replace (N.to_nat (3 * rho + n + 4)) with (S (3 + (3 * N.to_nat rho + N.to_nat n)))%nat by lia. exact R.
Qed.
Definition ebF (st : rst) (G h : N) : option (N * N) :=
  let '(Fm, rho, n) := st in
  match Fm with
  | FE q t1 =>
    if (Nat.leb 1 q && (rho <? lin3e0_fastphi.LpF q))%bool then
      let w := blkFast q rho in
      match adv q (Ev w) w G with
      | Some (X, b) =>
        if b =? 1 then
          let n1 := n + cellsW w + (G - b) - cellsW X in
          match trn0 8 X 0 with
          | Some (X1, w1, j0) =>
            match w1 with
            | [] => None
            | _ :: _ =>
              match rndc false (removelast w1), winx (last w1 pA) with
              | (v1, false, true), Some (y, z, c0) =>
                match normG 6 (v1 ++ [y; z]) 0 0 with
                | Some (Zf, j, k) =>
                  match okGS Zf with
                  | Some (l0, sl) =>
                    let rhoF := l0 - sl - 1 in
                    let used := 4 + N.of_nat c0 + 4 * k + usedFN (FE (S q) t1) rhoF rhoF + cOvN (S q) in
                    if used <=? h then Some (3 * rhoF + (n1 + 3 * j0 + 6 + 3 * j) + 4, h - used) else None
                  | None => None
                  end
                | None => None
                end
              | _, _ => None
              end
            end
          | None => None
          end
        else None
      | None => None
      end
    else None
  | _ => None
  end.
End lin3e58_eb.

Module lin3e58_split.
Import lin3t_round lin3b1_jump lin3e50_sweep lin3e58_eb.
Local Open Scope nat_scope. Local Open Scope N_scope.
Definition lifeNeed (st1 : rst) : N :=
  let '(Fm, rho, n) := st1 in match Fm with FE q t1 => usedFN Fm rho rho + cOvN q | _ => 0 end.
End lin3e58_split.

Module lin3e98_train.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e49_te lin3e50_btrain lin3s7_blk lin3s7_cells lin3e15_psi
 lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e51_wake lin3e51_wakef
 lin3e51_vseg.
Local Open Scope Z_scope.
Lemma Ew_mod4 w : exists m, Ew w = 4 * m.
Proof.
  induction w as [|x v [m IH]]; [exists 0; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + m). ring.
Qed.
Lemma Ew_pb X b : (b <= 2)%N -> Ew (X ++ [pb b]) = 4 * Ew X + 4 - 4 * Z.of_N b.
Proof.
  intro H. rewrite Ew_app. cbn [length]. change (4 ^ Z.of_nat 1) with 4.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia.
Qed.
Lemma Ew_pbD X b : (b <= 2)%N -> Ew (X ++ [pb b; pD]) = 16 * Ew X + 16 - 16 * Z.of_N b.
Proof.
  intro H. rewrite Ew_app. cbn [length]. change (4 ^ Z.of_nat 2) with 16.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia.
Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Lemma wnormX T (HT : T = tE \/ T = t1) : forall m w, (N.to_nat (nfrz w) <= m)%nat -> w <> [] -> 0 <= Ew w ->
  exists w' j, length w' = length w /\ Ew w' = Ew w /\ ~ In pBp w' /\
    forall l n r, cfgR l n (regU U w) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction m as [|m IH]; intros w Hm Hne H0; destruct (rnd w) as [[w1 c] e] eqn:E;
    destruct (rnd_law w w1 c e E) as (L & EE & [(-> & Hb & EC) | (-> & EF & EC)]);
    try (exists w, 0%nat; repeat split; try assumption; intros; apply evstep_refl).
  - lia.
  - assert (Ec := no_carry w w1 c false Hne H0 E). subst c. cbn [b2z b2n] in *.
    destruct (IH w1 ltac:(lia) (ne_len w w1 Hne L) ltac:(lia)) as (w' & j & L' & E' & Hb' & R').
    exists w', (S j). split; [lia|]. split; [lia|]. split; [exact Hb'|]. intros l n r.
    pose proof (wround U w T l n r HU HT w1 false false E) as R. cbn [addLast] in R.
    eapply evstep_trans; [apply progress_evstep; exact R|].
    replace (3 * S j + n)%nat with (3 * j + (3 + n))%nat by lia. apply R'.
Qed.
Lemma wjumpX T (HT : T = tE \/ T = t1) : forall k w, w <> [] -> 0 <= Ew w - 4 * Z.of_nat k ->
  exists w' j, length w' = length w /\ Ew w' = Ew w - 4 * Z.of_nat k /\ ~ In pBp w' /\
    forall l n r, cfgR l n (regU U w) (tc T *> [S0]^^(4 * k) *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction k as [|k IH]; intros w Hne H0.
  - destruct (wnormX T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w' & j & L & E & Hb & R).
    exists w', j. repeat split; try assumption; try lia.
  - destruct (wnormX T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w0 & j0 & L0 & E0 & Hb0 & R0).
    assert (Hne0 := ne_len w w0 Hne L0).
    destruct (rnd w0) as [[w1 c] e] eqn:E.
    destruct (rnd_law w0 w1 c e E) as (L1 & EE & [(-> & _ & EC) | (-> & EF & _)]).
    + assert (Ec := no_carry w0 w1 c true Hne0 ltac:(lia) E). subst c. cbn [b2z b2n] in *.
      destruct (IH w1 (ne_len w0 w1 Hne0 L1) ltac:(lia)) as (w' & j & L' & E' & Hb' & R').
      exists w', (j + 1 + j0)%nat. split; [lia|]. split; [lia|]. split; [exact Hb'|]. intros l n r.
      replace (4 * S k)%nat with (4 + 4 * k)%nat by lia. rewrite lpow_add, Str_app_assoc.
      pose proof (wround U w0 T l (3 * j0 + n) ([S0]^^(4 * k) *> r) HU HT w1 false true E) as R1. cbn [addLast] in R1.
      eapply evstep_trans; [apply R0|]. eapply evstep_trans; [apply progress_evstep; exact R1|].
      replace (3 * (j + 1 + j0) + n)%nat with (3 * j + (3 + (3 * j0 + n)))%nat by lia. apply R'.
    + exfalso. destruct (bfree_or_split w0) as [Hb | (u & v & -> & _)].
      * destruct (rndc_law w0 true w1 c false Hb E) as (_ & Hf & _). discriminate.
      * apply Hb0. apply in_or_app. right. left. reflexivity.
Qed.
Lemma jumpE T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\ ~ In pBp X /\
    forall l n rr, cfgR l n (regU U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0. pose proof (N.div_mod G 4 ltac:(lia)) as ED. pose proof (N.mod_lt G 4 ltac:(lia)) as HM.
  set (k := N.to_nat (G / 4)).
  assert (EG : N.to_nat G = (4 * k + N.to_nat (G mod 4))%nat) by (unfold k; lia).
  destruct (wjumpX T HT k w Hne ltac:(unfold k; lia)) as (X & j & L & E & Hb & R).
  exists X, j. split; [exact L|]. split; [unfold k in E; lia|]. split; [exact Hb|]. intros l n rr.
  rewrite EG, lpow_add, Str_app_assoc. apply R.
Qed.
Lemma markE w G : w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists Z j, length Z = S (length w) /\ Ew Z = 4 * (Ew w - Z.of_N G) + 4 /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> rr) -[tm]->* cfgR l (3 * j + n) (regU U Z) (tc tE *> rr).
Proof.
  intros Hne Hb H0.
  destruct (jumpE tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & R).
  exists (X ++ [pb (G mod 4)]), j. split; [rewrite length_app; cbn [length]; lia|].
  split; [rewrite (Ew_pb X _ Hb), E; lia|]. intros l n rr.
  pose proof (ident_m U X (G mod 4) l (3 * j + n) rr Hb) as EI. unfold rg in EI. unfold regU. rewrite <- EI. apply R.
Qed.
Fixpoint AnyE (I : Z) (G : N) (hs : list N) : Prop :=
  match hs with
  | [] => True
  | h :: hs' => (G mod 4 <= 2)%N /\ 0 <= I + Z.of_N (G mod 4) /\ AnyE (4 * I + 4 - Z.of_N h) h hs'
  end.
Fixpoint lastG (G : N) (hs : list N) : N := match hs with [] => G | h :: hs' => lastG h hs' end.
Theorem abs_anyE hs : forall w G, w <> [] -> AnyE (Ew w - Z.of_N G) G hs ->
  exists Zf j, length Zf = (length w + length hs)%nat /\ Ew Zf - Z.of_N (lastG G hs) = absI (Ew w - Z.of_N G) hs /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U Zf) (tc tE *> [S0]^^(N.to_nat (lastG G hs)) *> rr).
Proof.
  induction hs as [|h hs IH]; intros w G Hne HA.
  - exists w, 0%nat. cbn [length absI lastG map trainR]. split; [lia|]. split; [reflexivity|intros; apply evstep_refl].
  - cbn [AnyE] in HA. destruct HA as (Hb & H0 & HA).
    destruct (markE w G Hne Hb ltac:(lia)) as (Z & j1 & LZ & EZ & RZ).
    assert (HZne : Z <> []) by (intro E0; subst Z; discriminate).
    assert (EI : Ew Z - Z.of_N h = 4 * (Ew w - Z.of_N G) + 4 - Z.of_N h) by lia.
    rewrite <- EI in HA.
    destruct (IH Z h HZne HA) as (Zf & j2 & LF & EF & RF).
    exists Zf, (j2 + j1)%nat. cbn [length absI lastG map trainR]. split; [lia|]. split; [rewrite EF, EI; reflexivity|].
    intros l n rr. eapply evstep_trans; [apply RZ|].
    replace (3 * (j2 + j1) + n)%nat with (3 * j2 + (3 * j1 + n))%nat by lia. apply RF.
Qed.
Theorem db_law w G (g : nat) : hok U = true -> w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  12 * Z.of_nat (length w + 2) <= 16 * (Ew w - Z.of_N G) + 16 -> (12 * (length w + 2) <= g)%nat ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + 2)%nat /\ Ew Z + Z.of_nat ck = 16 * (Ew w - Z.of_N G) + 16 /\
    (ck <= 12 * (length w + 2))%nat /\ (exists m, ck = 4 * m)%nat /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> Db *> [S0]^^g *> rr) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne Hb H0 HS Hg.
  destruct (jumpE tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & R).
  set (W := X ++ [pb (G mod 4); pD]).
  assert (LW : length W = (length w + 2)%nat) by (unfold W; rewrite length_app; cbn [length]; lia).
  assert (EW : Ew W = 16 * (Ew w - Z.of_N G) + 16) by (unfold W; rewrite (Ew_pbD X _ Hb), E; lia).
  assert (HWne : W <> []) by (intro E0; rewrite E0 in LW; cbn in LW; lia).
  pose proof (fun l n r => norm_run false t1 U W l n r HH (or_intror eq_refl) HWne ltac:(rewrite LW, EW; exact HS)) as NR.
  cbv zeta in NR. set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *. clearbody k Z.
  destruct (NR 0inf 0%nat 0inf) as (_ & A & B & C & D & F & F2 & _).
  exists Z, (k + j)%nat, (ckW W Z). split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [clear - F F2 LW; lia|].
  split.
  { destruct (Ew_mod4 W) as [m1 E1]. destruct (Ew_mod4 Z) as [m2 E2]. exists (Z.to_nat (m1 - m2)). unfold ckW in *. lia. }
  intros l n rr. eapply evstep_trans; [apply R|].
  pose proof (ident_b U X (G mod 4) l (3 * j + n) ([S0]^^g *> rr) Hb) as EI. unfold rg in EI. unfold regU. rewrite EI. fold W.
  replace g with (ckW W Z + (g - ckW W Z))%nat at 1 by lia. rewrite lpow_add, Str_app_assoc.
  destruct (NR l (3 * j + n)%nat ([S0]^^(g - ckW W Z) *> rr)) as (RN & _). cbn [rin tin] in RN.
  replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by (clear;lia). exact RN.
Qed.
End TE.
Lemma six_mod4 j : ((6 * lin3e0_fastphi.LpF j) mod 4 = 2)%N.
Proof.
  rewrite lin3e0_fastphi.LpF_eq. destruct j as [|j]; [reflexivity|]. rewrite LpN_S.
  replace (6 * (4 * LpN j + 1))%N with (2 + (6 * LpN j + 1) * 4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma AnyE_dts p : forall I G c, (G mod 4 = 2)%N -> 0 <= c -> 4 ^ Z.of_nat p + c <= I ->
  AnyE I G (dtsN p) /\ 1 + c <= absI I (dtsN p) /\ (lastG G (dtsN p) mod 4 = 2)%N.
Proof.
  induction p as [|p IH]; intros I G c HG Hc HI.
  - cbn [dtsN AnyE absI lastG]. change (4 ^ Z.of_nat 0) with 1 in HI. repeat split; [lia|exact HG].
  - cbn [dtsN AnyE absI lastG]. pose proof (six_LZ p) as E6. pose proof (p4pos p) as HP. rewrite p4S in HI.
    destruct (IH (4 * I + 4 - Z.of_N (6 * lin3e0_fastphi.LpF p)) (6 * lin3e0_fastphi.LpF p)%N c (six_mod4 p) Hc ltac:(lia)) as (A & B & C).
    split; [|split; [exact B|exact C]]. split; [lia|]. split; [lia|exact A].
Qed.
Theorem dead_law U w G p (g : nat) : hok U = true -> w <> [] -> (G mod 4 = 2)%N ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (length w + p + 2) <= Ew w - Z.of_N G -> (12 * (length w + p + 2) <= g)%nat ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + p + 2)%nat /\
    Ew Z + Z.of_nat ck = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    (ck <= 12 * (length w + p + 2))%nat /\ (exists m, ck = 4 * m)%nat /\
    forall l n rr, cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts p) (Db *> [S0]^^g *> rr)) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne HG HI Hg. pose proof (hok_le U HH) as HU.
  destruct (AnyE_dts p (Ew w - Z.of_N G) G (12 * Z.of_nat (length w + p + 2)) HG ltac:(lia) HI) as (HA & HB & HC).
  destruct (abs_anyE U HU (dtsN p) w G Hne HA) as (Zf & j1 & LF & EF & RF). rewrite dtsN_length in LF.
  assert (HZne : Zf <> []) by (intro E0; subst Zf; destruct w; [congruence|discriminate]).
  set (Gf := lastG G (dtsN p)) in *.
  destruct (db_law U HU Zf Gf g HH HZne ltac:(clear - Gf HC;lia) ltac:(clear - EF Gf HB HC LF;lia) ltac:(rewrite LF; (clear - EF Gf HB LF;lia)) ltac:(rewrite LF; (clear - Hg;lia)))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & R).
  exists Z, (k + j1)%nat, ck. rewrite LF in A3, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [(clear - A4 EF Gf HC HG;lia)|].
  split; [exact A5|]. split; [exact A6|]. intros l n rr.
  rewrite <- dts_dtsN. eapply evstep_trans; [apply RF|].
  replace (3 * (k + j1) + n)%nat with (3 * k + (3 * j1 + n))%nat by (clear;lia). apply R.
Qed.
End lin3e98_train.

Module lin3e106_kc.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e58_eb lin3e35_kap lin3r20_round.
Local Open Scope Z_scope.
Lemma cOvn_gen n : Z.of_nat (lin3e58_eb.cOvn (S n)) + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n)).
Proof.
  pose proof (lin3e58_eb.cOvn_spec (S n)) as HO. apply roundT_cells in HO. rewrite !rl_enc in HO.
  unfold phiE in HO. cbn [dsum length tlen tc] in HO. rewrite !dsum_app, !length_app, !len_dg in HO. cbn [dsum length] in HO.
  pose proof (blkN_eq (S n) 0) as B0. pose proof (blkN_eq (S n) (Lp (S n) - 1)) as B1.
  pose proof (LpN_eq (S n)) as EL. pose proof (LpN_pos (S n)) as HLp.
  replace (N.of_nat (Lp (S n) - 1)) with (LpN (S n) - 1)%N in B1 by lia. change (N.of_nat 0) with 0%N in B0.
  rewrite <- B0, <- B1 in HO. rewrite !blkN_length in HO.
  pose proof (dsum_dg (blkN (S n) 0)) as D0. pose proof (dsum_dg (blkN (S n) (LpN (S n) - 1))) as D1.
  unfold kapG. set (w1 := blkN (S n) (LpN (S n) - 1)) in *.
  cbn [blkN N.eqb] in D0. cbv zeta in D0. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl] in D0.
  cbn [blkN N.eqb] in HO. cbv zeta in HO. lia.
Qed.
Section KapQ.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let q := (2 * P0 + 5)%nat.
Local Open Scope N_scope.
Theorem kap2_P0 : kapG 2 P0 = N.of_nat P0.
Proof using Hk.
  rewrite (kapB_fam k 2 P0 1) by (unfold P0, P0K, lK; fold k; lia).
  rewrite tail1 by (unfold k; lia). unfold P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap2_q : kapG 2 q = N.of_nat q.
Proof using Hk.
  rewrite (kapP_fam k 2 q 0) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_q : kapG 1 q = N.of_nat q - 1.
Proof using Hk.
  rewrite (kapP_fam k 1 q 1) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail1 by (unfold k; lia). unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_Sq : kapG 1 (S q) = N.of_nat q + 1.
Proof using Hk.
  rewrite (kapP_fam k 1 (S q) 0) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem gB_Sq0 : gB (S q) 0 = N.of_nat q + 1.
Proof using Hk.
  unfold gB. rewrite blkS_0. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. pose proof kap1_q as E. unfold kapG in E. rewrite E.
  unfold q, P0, P0K. lia.
Qed.
Theorem cOvN_Sq : lin3e58_eb.cOvN (S q) = 4.
Proof using Hk.
  rewrite lin3e58_eb.cOvN_eq. pose proof (cOvn_gen q) as E. rewrite kap1_q, kap1_Sq in E.
  assert (1 <= N.of_nat q) by (unfold q; lia). lia.
Qed.
End KapQ.
End lin3e106_kc.

Module lin3e60_c0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d24_leftend
 lin3r20_round lin3s7_blk lin3e15_psi lin3e15_cross lin3e17_val lin3e22_aend lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end lin3e25_body
 lin3e48_abse lin3e50_btrain lin3e51_blife lin3e51_wake lin3e51_wakef lin3e58_eb lin3e56_memo.
Lemma tail_train q r : mk6 *> retS (dstk q) (rs [T0] ([S1] *> r)) = trainR (dts (S q)) (Db *> r).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dstk]. rewrite retS_app. cbn [retS]. rewrite Nat.sub_diag. cbn [lpow Str_app app].
  change (dts (S (S q))) with (6 * Lp (S q) :: dts (S q)). cbn [trainR]. rewrite <- IH.
  replace (lin3r6_desc.gtok (S q) - 2) with (6 * Lp (S q)) by (unfold lin3r6_desc.gtok; lia).
  reflexivity.
Qed.
Lemma dts_dtsN q : map N.to_nat (dtsN q) = dts q.
Proof.
  induction q as [|q IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Lemma some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H. injection H. auto. Qed.
Local Open Scope N_scope.
Lemma aend0_out p k0 jw x G g l rr : win0 p k0 jw x = true -> x < 2 * p4 (S p) -> 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z ->
  (1 <= p)%nat /\ AEndOut p true (wFresh (S p)) G 2 g l rr.
Proof.
  unfold win0. intros HW Hxlt HG Hg ET.
  apply andb_prop in HW as [HW H8]. apply andb_prop in HW as [HW H7]. apply andb_prop in HW as [HW H6].
  apply andb_prop in HW as [HW H5]. apply andb_prop in HW as [HW H4]. apply andb_prop in HW as [HW H3].
  apply andb_prop in HW as [H1' H2].
  apply Nat.leb_le in H1'. apply Nat.leb_le in H2. apply Nat.leb_le in H3. apply N.leb_le in H4. apply N.eqb_eq in H5.
  apply negb_true_iff in H6. apply N.eqb_neq in H6. apply okb_ok in H7.
  destruct (rev (lowW x jw)) as [|[] [|[] rw1]] eqn:ER; try discriminate.
  destruct (lin3e15_cross.okGS (rev rw1 ++ [pA; pDp])) as [[l0 sl0]|] eqn:EK; [|discriminate].
  apply N.leb_le in H8.
  assert (EW : lowW x jw = rev rw1 ++ [pB; pA]).
  { rewrite <- (rev_involutive (lowW x jw)), ER. cbn [rev]. rewrite <- app_assoc. reflexivity. }
  destruct (fresh_reg (S p) ltac:(clear;lia)) as (ERg & Hw & Lw & H1).
  split; [(clear - H1' H2 H3 H6 HG;lia)|].
  exact (e22_aend0 p k0 jw x H1' H2 H3 H4 H5 Hxlt H6 true _ G 2 g l rr (rev rw1) l0 sl0 H7 EW EK H8 Hw Lw H1 HG Hg ET).
Qed.
Local Close Scope N_scope.
Theorem cycle0_gen p KAc KBc gA0 gB0 NA NB0 n0 G Fb R X : 1 <= p -> Forall (le 2) KAc -> Forall (le 2) KBc -> Fin X ->
  MemoAf p KAc KBc gA0 NA -> MemoB0f p KAc KBc gA0 gB0 NB0 ->
  Start p KAc G Fb R -[tm]->+ lin3w_wipe.CHr 0inf (KAc ++ KA) (repeat Tp (S n0)) X ->
  NB0 <= n0 -> NA <= gd p ->
  (Kd p <= Z.of_nat (n0 - (S (mA p gA0 gB0 0) - gB0)) - Uout p)%Z ->
  Start p KAc G Fb R -[tm]->+
  SA p KAc gA0 gB0 0 (Z.to_N (Z.of_nat (n0 - (S (mA p gA0 gB0 0) - gB0)) - Uout p - Kd p)) X.
Proof.
  intros Hp HKA HKB HX MA MB W1 HNB HNA HKd.
  set (dB := S (mA p gA0 gB0 0) - gB0) in *.
  set (y := (Z.of_nat (n0 - dB) - Uout p)%Z) in *.
  pose proof (ret_run KAc (repeat Tp (S n0)) X HKA eq_refl) as W2. rewrite rs_tl0_rep in W2.
  pose proof (MB n0 X HX HNB) as W3. fold dB in W3.
  pose proof (lin3m1_shed.train_free_x p y (n0 - dB) 0inf [] (KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold y; lia) HKd) as W4.
  cbn [app] in W4.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W4. cbn [hd tl lin3w_episodes.fw fold_left] in W4.
  rewrite (rs_tl0_rep 6) in W4. change lin3d27_death.Ddeath with Dd in W4. rewrite death_tail in W4.
  change (6 * Lp p) with (gd p) in W4.
  set (Y := trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (y - Kd p)) *> X)) in *.
  assert (HY : Fin Y) by (apply Fin_trainR, Fin_app, Fin_pow, HX).
  pose proof (ret_run KBc (repeat Tp (S (gd p - 1))) ([S0] *> Y) HKB eq_refl) as W5. rewrite rs_tl0_rep in W5.
  assert (Egd : 1 <= gd p) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  assert (E0 : [S0]^^(gd p - 1) *> [S0] *> Y = [S0]^^(gd p) *> Y).
  { replace (gd p) with (S (gd p - 1)) at 2 by lia.
    change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W5.
  pose proof (MA (gd p) Y HY HNA) as W6.
  eapply progress_trans; [exact W1|].
  eapply progress_evstep_trans; [exact W2|].
  eapply evstep_trans; [exact W3|].
  apply progress_evstep.
  eapply progress_trans; [exact W4|].
  eapply progress_evstep_trans; [exact W5|].
  unfold lin3e23_body.SA. cbn [seq map app trainR].
  replace (N.to_nat (Z.to_N (y - Kd p))) with (Z.to_nat (y - Kd p)) by (clear - y;lia).
  exact W6.
Qed.
Local Open Scope Z_scope.
Lemma Fin_fzB Pb v : Fin v -> Fin (fzB Pb v).
Proof. intro H. unfold fzB. apply (Fin_app (repeat S1 7)). rewrite rs_flat. apply Fin_app. exact H. Qed.
End lin3e60_c0.

Module lin3e54_e3end.
Local Open Scope N_scope.
Definition z3_g2 : N := 0x169b80b77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777767617864444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444443eef84eb5ca222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221df364195555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555552905.
Definition y3_s : N := 0x92ae7d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27cffd5ae287d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d160d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27d27df46.
Definition y3_n : N := 0x590fd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554aa6296a66666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666040c.
Definition y3_G : N := 0x169b80b77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777767617864444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444443eef5a40b1f777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777348b96eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa954d.
End lin3e54_e3end.

Module lin3e121_law.
Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3d25_train lin3e49_te lin3e50_btrain lin3s7_blk lin3s7_cells lin3e15_psi lin3e17_word
 lin3e17_val lin3e17_any lin3e48_abse lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e51_wake lin3e51_wakef lin3e51_vseg.
Local Open Scope Z_scope.
Section TEC.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Lemma wnormC T (HT : T = tE \/ T = t1) : forall m w, (N.to_nat (nfrz w) <= m)%nat -> w <> [] -> 0 <= Ew w ->
  exists w' j, length w' = length w /\ Ew w' = Ew w /\ ~ In pBp w' /\ (N.of_nat (3 * j) + cellsW w' = cellsW w)%N /\
    forall l n r, cfgR l n (regU U w) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction m as [|m IH]; intros w Hm Hne H0; destruct (rnd w) as [[w1 c] e] eqn:E;
    destruct (rnd_law w w1 c e E) as (L & EE & [(-> & Hb & EC) | (-> & EF & EC)]);
    try (exists w, 0%nat; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hb|]; split; [cbn; lia|]; intros; apply evstep_refl).
  - lia.
  - assert (Ec := no_carry w w1 c false Hne H0 E). subst c. cbn [b2z b2n] in *.
    destruct (IH w1 ltac:(lia) (ne_len w w1 Hne L) ltac:(lia)) as (w' & j & L' & E' & Hb' & Q' & R').
    exists w', (S j). split; [lia|]. split; [lia|]. split; [exact Hb'|]. split; [lia|]. intros l n r.
    pose proof (wround U w T l n r HU HT w1 false false E) as R. cbn [addLast] in R.
    eapply evstep_trans; [apply progress_evstep; exact R|].
    replace (3 * S j + n)%nat with (3 * j + (3 + n))%nat by lia. apply R'.
Qed.
Lemma wjumpC T (HT : T = tE \/ T = t1) : forall k w, w <> [] -> 0 <= Ew w - 4 * Z.of_nat k ->
  exists w' j, length w' = length w /\ Ew w' = Ew w - 4 * Z.of_nat k /\ ~ In pBp w' /\
    (N.of_nat (3 * j) + cellsW w' = cellsW w + 4 * N.of_nat k)%N /\
    forall l n r, cfgR l n (regU U w) (tc T *> [S0]^^(4 * k) *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction k as [|k IH]; intros w Hne H0.
  - destruct (wnormC T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w' & j & L & E & Hb & Q & R).
    exists w', j. repeat split; try assumption; try lia.
  - destruct (wnormC T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w0 & j0 & L0 & E0 & Hb0 & Q0 & R0).
    assert (Hne0 := ne_len w w0 Hne L0).
    destruct (rnd w0) as [[w1 c] e] eqn:E.
    destruct (rnd_law w0 w1 c e E) as (L1 & EE & [(-> & _ & EC) | (-> & EF & _)]).
    + assert (Ec := no_carry w0 w1 c true Hne0 ltac:(lia) E). subst c. cbn [b2z b2n] in *.
      destruct (IH w1 (ne_len w0 w1 Hne0 L1) ltac:(lia)) as (w' & j & L' & E' & Hb' & Q' & R').
      exists w', (j + 1 + j0)%nat. split; [lia|]. split; [lia|]. split; [exact Hb'|]. split; [lia|]. intros l n r.
      replace (4 * S k)%nat with (4 + 4 * k)%nat by lia. rewrite lpow_add, Str_app_assoc.
      pose proof (wround U w0 T l (3 * j0 + n) ([S0]^^(4 * k) *> r) HU HT w1 false true E) as R1. cbn [addLast] in R1.
      eapply evstep_trans; [apply R0|]. eapply evstep_trans; [apply progress_evstep; exact R1|].
      replace (3 * (j + 1 + j0) + n)%nat with (3 * j + (3 + (3 * j0 + n)))%nat by lia. apply R'.
    + exfalso. destruct (bfree_or_split w0) as [Hb | (u & v & -> & _)].
      * destruct (rndc_law w0 true w1 c false Hb E) as (_ & Hf & _). discriminate.
      * apply Hb0. apply in_or_app. right. left. reflexivity.
Qed.
Lemma jumpC T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\
    (N.of_nat (3 * j) + cellsW X + G mod 4 = cellsW w + G)%N /\
    forall l n rr, cfgR l n (regU U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0. pose proof (N.div_mod G 4 ltac:(clear;lia)) as ED. pose proof (N.mod_lt G 4 ltac:(lia)) as HM.
  set (k := N.to_nat (G / 4)).
  assert (EG : N.to_nat G = (4 * k + N.to_nat (G mod 4))%nat) by (unfold k; lia).
  destruct (wjumpC T HT k w Hne ltac:(unfold k; lia)) as (X & j & L & E & Hb & Q & R).
  exists X, j. split; [exact L|]. split; [unfold k in E; lia|]. split; [unfold k in Q; lia|]. intros l n rr.
  rewrite EG, lpow_add, Str_app_assoc. apply R.
Qed.
Lemma markC w G : w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists Z j, length Z = S (length w) /\ Ew Z = 4 * (Ew w - Z.of_N G) + 4 /\
    (N.of_nat (3 * j) + cellsW Z = cellsW w + G)%N /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> rr) -[tm]->* cfgR l (3 * j + n) (regU U Z) (tc tE *> rr).
Proof.
  intros Hne Hb H0.
  destruct (jumpC tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & Q & R).
  exists (X ++ [pb (G mod 4)]), j. split; [rewrite length_app; cbn [length]; lia|].
  split; [rewrite (lin3e98_train.Ew_pb X _ Hb), E; lia|].
  split; [rewrite (cells_pb X _ Hb); lia|]. intros l n rr.
  pose proof (ident_m U X (G mod 4) l (3 * j + n) rr Hb) as EI. unfold rg in EI. unfold regU. rewrite <- EI. apply R.
Qed.
Theorem abs_anyC hs : forall w G, w <> [] -> lin3e98_train.AnyE (Ew w - Z.of_N G) G hs ->
  exists Zf j, length Zf = (length w + length hs)%nat /\
    Ew Zf - Z.of_N (lin3e98_train.lastG G hs) = absI (Ew w - Z.of_N G) hs /\
    (N.of_nat (3 * j) + cellsW Zf + lin3e98_train.lastG G hs = cellsW w + G + sumN hs)%N /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U Zf) (tc tE *> [S0]^^(N.to_nat (lin3e98_train.lastG G hs)) *> rr).
Proof.
  induction hs as [|h hs IH]; intros w G Hne HA.
  - exists w, 0%nat. cbn [length absI lin3e98_train.lastG map trainR sumN]. split; [lia|]. split; [reflexivity|].
    split; [lia|intros; apply evstep_refl].
  - cbn [lin3e98_train.AnyE] in HA. destruct HA as (Hb & H0 & HA).
    destruct (markC w G Hne Hb ltac:(lia)) as (Z & j1 & LZ & EZ & QZ & RZ).
    assert (HZne : Z <> []) by (intro E0; subst Z; discriminate).
    assert (EI : Ew Z - Z.of_N h = 4 * (Ew w - Z.of_N G) + 4 - Z.of_N h) by lia.
    rewrite <- EI in HA.
    destruct (IH Z h HZne HA) as (Zf & j2 & LF & EF & QF & RF).
    exists Zf, (j2 + j1)%nat. cbn [length absI lin3e98_train.lastG map trainR sumN]. split; [lia|]. split; [rewrite EF, EI; reflexivity|].
    split; [lia|].
    intros l n rr. eapply evstep_trans; [apply RZ|].
    replace (3 * (j2 + j1) + n)%nat with (3 * j2 + (3 * j1 + n))%nat by lia. apply RF.
Qed.
End TEC.
Lemma itw_law k : forall W, exists e c : nat, (e <= k)%nat /\
  Ew (itw k W) = Ew W - 4 * Z.of_nat e + Z.of_nat c * 4 ^ Z.of_nat (S (length W)) /\
  (N.of_nat (3 * k) + cellsW (itw k W) + N.of_nat c = cellsW W + 4 * N.of_nat e)%N.
Proof.
  induction k as [|k IH]; intro W.
  - exists 0%nat, 0%nat. cbn [itw]. split; [lia|]. split; lia.
  - cbn [itw]. destruct (IH (rw W)) as (e & c & He & EE & EC). unfold rw in *.
    destruct (rnd W) as [[w1 c1] e1] eqn:E. cbn [fst] in *.
    destruct (rnd_law W w1 c1 e1 E) as (L & E1 & [(-> & _ & C1) | (-> & _ & C1)]); rewrite L in EE; cbn [b2z] in E1.
    + exists (S e), (c + (if c1 then 1 else 0))%nat. split; [lia|]. destruct c1; cbn [b2z b2n] in *; split; lia.
    + exists e, (c + (if c1 then 1 else 0))%nat. split; [lia|]. destruct c1; cbn [b2z b2n] in *; split; lia.
Qed.
Lemma p4_12 n : 12 * Z.of_nat n < 4 ^ Z.of_nat (S n).
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite (p4S (S n)). pose proof (p4pos n). pose proof (p4S n).
  set (X := 4 ^ Z.of_nat (S n)) in *. clearbody X. lia.
Qed.
Lemma itw_cells k W : (k <= 3 * length W)%nat -> Ew (itw k W) <= Ew W ->
  (N.of_nat (3 * k) + cellsW (itw k W) = cellsW W + Z.to_N (Ew W - Ew (itw k W)))%N.
Proof.
  intros Hk HE. destruct (itw_law k W) as (e & c & He & EE & EC).
  pose proof (p4_12 (length W)) as HP. pose proof (p4pos (S (length W))) as H0.
  assert (Hc : c = 0%nat).
  { destruct c as [|c]; [reflexivity|]. exfalso.
    assert (4 ^ Z.of_nat (S (length W)) <= Z.of_nat (S c) * 4 ^ Z.of_nat (S (length W))) by nia. lia. }
  subst c. lia.
Qed.
Section DBC.
Variable U : list nat.
Theorem db_lawC w G : hok U = true -> w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  12 * Z.of_nat (length w + 2) <= 16 * (Ew w - Z.of_N G) + 16 ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + 2)%nat /\ Ew Z + Z.of_nat ck = 16 * (Ew w - Z.of_N G) + 16 /\
    (ck <= 12 * (length w + 2))%nat /\
    (N.of_nat (3 * k) + cellsW Z = cellsW w + G + 1 + N.of_nat ck)%N /\
    forall g, (ck <= g)%nat ->
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> Db *> [S0]^^g *> rr) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne Hb H0 HS. pose proof (hok_le U HH) as HU.
  destruct (jumpC U HU tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & Q & R).
  set (W := X ++ [pb (G mod 4); pD]).
  assert (LW : length W = (length w + 2)%nat) by (unfold W; rewrite length_app; cbn [length]; lia).
  assert (EW : Ew W = 16 * (Ew w - Z.of_N G) + 16) by (unfold W; rewrite (lin3e98_train.Ew_pbD X _ Hb), E; lia).
  assert (CW : (cellsW W = cellsW X + G mod 4 + 1)%N) by (unfold W; apply (cells_pbD X _ Hb)).
  assert (HWne : W <> []) by (intro E0; rewrite E0 in LW; cbn in LW; lia).
  pose proof (fun l n r => norm_run false t1 U W l n r HH (or_intror eq_refl) HWne ltac:(rewrite LW, EW; exact HS)) as NR.
  cbv zeta in NR. pose proof (itw_cells (tnorm (3 * length W) W) W) as IC.
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *. clearbody k Z.
  destruct (NR 0inf 0%nat 0inf) as (_ & A & B & C & D & F & F2 & _).
  specialize (IC F2 ltac:(lia)).
  exists Z, (k + j)%nat, (ckW W Z). split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [clear - F F2 LW; lia|].
  split; [unfold ckW in *; lia|].
  intros g Hg l n rr. eapply evstep_trans; [apply R|].
  pose proof (ident_b U X (G mod 4) l (3 * j + n) ([S0]^^g *> rr) Hb) as EI. unfold rg in EI. unfold regU. rewrite EI. fold W.
  replace g with (ckW W Z + (g - ckW W Z))%nat at 1 by (clear - D Hg W;lia). rewrite lpow_add, Str_app_assoc.
  destruct (NR l (3 * j + n)%nat ([S0]^^(g - ckW W Z) *> rr)) as (RN & _). cbn [rin tin] in RN.
  replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact RN.
Qed.
End DBC.
Lemma AnyE_dts2 p : forall I G c, (G mod 4 <= 2)%N -> 0 <= c -> 4 ^ Z.of_nat p + c <= I ->
  lin3e98_train.AnyE I G (dtsN p) /\ 1 + c <= absI I (dtsN p) /\ (lin3e98_train.lastG G (dtsN p) mod 4 <= 2)%N.
Proof.
  intros I G c HG Hc HI. destruct p as [|p].
  - cbn [dtsN lin3e98_train.AnyE absI lin3e98_train.lastG]. change (4 ^ Z.of_nat 0) with 1 in HI. repeat split; [(clear - HI;lia)|exact HG].
  - cbn [dtsN lin3e98_train.AnyE absI lin3e98_train.lastG]. pose proof (six_LZ p) as E6. pose proof (p4pos p) as HP. rewrite p4S in HI.
    destruct (lin3e98_train.AnyE_dts p (4 * I + 4 - Z.of_N (6 * lin3e0_fastphi.LpF p)) (6 * lin3e0_fastphi.LpF p)%N c
                (lin3e98_train.six_mod4 p) Hc ltac:(lia)) as (A & B & C).
    split; [|split; [exact B|rewrite C; lia]]. split; [exact HG|]. split; [(clear - HI Hc;lia)|exact A].
Qed.
Theorem dead_lawC U w G p : hok U = true -> w <> [] -> (G mod 4 <= 2)%N ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (length w + p + 2) <= Ew w - Z.of_N G ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + p + 2)%nat /\
    Ew Z + Z.of_nat ck = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    (ck <= 12 * (length w + p + 2))%nat /\
    (N.of_nat (3 * k) + cellsW Z = cellsW w + G + sumN (dtsN p) + 1 + N.of_nat ck)%N /\
    forall g, (ck <= g)%nat ->
    forall l n rr, cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts p) (Db *> [S0]^^g *> rr)) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne HG HI. pose proof (hok_le U HH) as HU.
  destruct (AnyE_dts2 p (Ew w - Z.of_N G) G (12 * Z.of_nat (length w + p + 2)) HG ltac:(lia) HI) as (HA & HB & HC).
  destruct (abs_anyC U HU (dtsN p) w G Hne HA) as (Zf & j1 & LF & EF & QF & RF). rewrite dtsN_length in LF.
  assert (HZne : Zf <> []) by (intro E0; subst Zf; destruct w; [congruence|discriminate]).
  set (Gf := lin3e98_train.lastG G (dtsN p)) in *.
  destruct (db_lawC U Zf Gf HH HZne HC ltac:(lia) ltac:(rewrite LF; lia))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & R).
  exists Z, (k + j1)%nat, ck. rewrite LF in A3, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [(clear - A4 EF Gf;lia)|].
  split; [exact A5|]. split; [(clear - A6 Gf QF;lia)|]. intros g Hg l n rr.
  rewrite <- dts_dtsN. eapply evstep_trans; [apply RF|].
  replace (3 * (k + j1) + n)%nat with (3 * k + (3 * j1 + n))%nat by (clear;lia). apply R. exact Hg.
Qed.
End lin3e121_law.
