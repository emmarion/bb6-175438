(* A REGISTER AND ONE MARKER, then the register is used up. This is the step of the round trips at the left end of a level.
   A register of size P and index s0 has a gap that is - e cells shorter than its life, then a marker and H blanks. It takes the marker (settle for an even
   gap, land for an odd one), has one letter more, uses up that size in the H blanks (level_run), and is fresh again with size P. It leaves one block on its left.
   The block and the rest h of the gap follow from the price alone, whatever word the marker leaves. *)
From L3 Require Import b2_to_s3_walk c1_to_s8_bor c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_e24_law_p1 d25_to_s5_absorb
 e12_to_e12_place e54_to_e90_res e9_to_e16_pi landing one_fall r2_to_r6_sym r_to_t_count lin3c1_entry lin3d14_kappa lin3e16_child lin3e17_word.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e82_word.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp lin3d25_train
 lin3d32_rho lin3d32_climb lin3s2_train lin3e12_place lin3e9_unit lin3e15_psi lin3e16_child lin3e24_coord lin3r13_psi lin3e82_word.
Local Open Scope Z_scope.
Lemma cO_dsum P s : cO P (N.of_nat s) = Z.of_nat (dsum (phiO P s)) + 3 * Z.of_nat (2 * P + 3).
Proof. unfold cO. rewrite phiON_eq, rl_enc, len_phiO. lia. Qed.
Lemma UO_psi P s : (s <= 2 * Lp P)%nat -> UO P t1 s = psi (FO P tE) (N.of_nat s) + cO P 0.
Proof.
  intro Hs. rewrite (UO_formula P t1 s Hs), psiO_cells, (cO_dsum P s).
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
(* the cells that a register uses up, by its value *)
Lemma UO_reg M s hb w : (1 <= M)%nat -> okG w -> length w = M -> enc (phiO M s) = reg hb w -> UO M t1 s = Ew w + bank hb M + c1 M.
Proof.
  intros M1 K Le E. destruct (reg_index M hb w K Le) as (i & A & F & V). rewrite LpN_eq in A.
  assert (U : UO M t1 s = UO M t1 (N.to_nat i)) by (unfold UO; rewrite E, <- F; reflexivity).
  rewrite U, UO_psi, N2Nat.id, V, (c1_formula M M1) by lia. change 0%N with (N.of_nat 0). rewrite cO_dsum, dsum_phiO0. lia.
Qed.
Lemma index_word P s : (1 <= s <= 2 * Lp P)%nat -> exists hb w, okG w /\ length w = P /\ enc (phiO P s) = reg hb w.
Proof.
  intro H. unfold phiO. rewrite (proj2 (Nat.eqb_neq s 0)) by lia. destruct (Nat.leb_spec s (Lp P)).
  - exists false, (blk P (s - 1)). split; [apply ew_blk; lia|]. split; [apply blk_len|reflexivity].
  - exists true, (blk P (s - Lp P - 1)). split; [apply ew_blk; lia|]. split; [apply blk_len|reflexivity].
Qed.
(* The offset e stays below the threshold of a normal word, and the gap H behind the marker is wide enough to settle the new word. An odd offset needs the room of the landing besides. *)
Definition fits P e (H : nat) := e < - Tthr P /\ 4 * Z.of_nat P + 18 <= Z.of_nat H /\ (Z.odd e = true -> (2 <= P)%nat /\ room P (2 - c1 P - e - e mod 4) /\ 32 * Z.of_nat P + 30 <= Z.of_nat H).
Theorem one_marker P s0 n (e : Z) l (G H h : nat) r : let d := if Z.odd e then 1%nat else 0%nat in (1 <= P)%nat -> (s0 <= 2 * Lp P)%nat -> fits P e H ->
  Z.of_nat G = UO P t1 s0 + e -> Z.of_nat H = Hblank P e d h ->
  exists k, Z.of_nat (k + 4) = Vreg P n s0 - 3 * e + Fc P + gterm d - gterm 0 /\
    cfgR l n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (ls l [2; 3 + k]%nat) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros d HP Hs (He & HH & Rm) EG EH. pose proof (c1_formula P ltac:(lia)) as C1. pose proof (beta_c1 P ltac:(lia)) as Be.
  assert (T : Tthr P = c1 P - 2) by (unfold Tthr, lin3d14_kappa.e; lia).
  assert (Pos0 : (1 <= s0)%nat) by (destruct s0; [rewrite UO_zero in EG; exfalso|]; lia).
  destruct (index_word P s0 ltac:(lia)) as (hb & w & K & L & E0). pose proof (UO_reg P s0 hb w ltac:(lia) K L E0) as U0.
  destruct (UO_mod4 P t1 s0 (or_intror eq_refl) Hs) as [q Hq]. destruct (UO_mod4 P t1 (S P) (or_intror eq_refl) ltac:(pose proof (lin3d18_late.Lp_ge P); lia)) as [q1 C4]. fold (c1 P) in C4.
  pose proof (Nat.div_mod_eq G 4) as DG. pose proof (Nat.mod_upper_bound G 4 ltac:(lia)) as MG.
  assert (Crossing : exists hb' w' (G' : N) (f : nat), Reg (S P) hb' w' G' (4 * (2 - c1 P - e) - 2 + gterm d - gterm 0 - Z.of_nat H) /\
    forall c l (r : side), cfgR l c (reg hb w) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->* cfgR l (f + c) (reg hb' w') (tc t1 *> [S0]^^(N.to_nat G') *> r)).
  { unfold d in *. destruct (Z.odd e) eqn:Od.
    - change (gterm 1) with 24. change (gterm 0) with 0. apply Z.odd_spec in Od as [j Hj]. destruct (Rm eq_refl) as (P2 & Ro & Hr). destruct P as [|M]; [lia|].
      assert (GE : Z.of_N (N.of_nat G mod 4) = e mod 4) by (rewrite N2Z.inj_mod, nat_N_Z, EG, Hq, Z.add_comm, Z.mul_comm; apply Z.mod_add; lia).
      destruct (land M hb w (N.of_nat G) (N.of_nat H) (2 - c1 (S M) - e) ltac:(lia) L) as (w' & hb' & G' & A & _ & f & Run).
      + lia.
      + apply N.odd_spec. exists (Z.to_N (2 * Z.of_nat q + j)). clear - EG Hq Hj. lia.
      + cbv zeta. rewrite GE. exact Ro.
      + lia.
      + exists hb', w', G', f. split; [replace (4 * (2 - c1 (S M) - e) - 2 + 24 - 0 - Z.of_nat H) with (4 * (2 - c1 (S M) - e) + 22 - Z.of_N (N.of_nat H)) by lia; exact A|].
        intros c l' r'. pose proof (Run c l' r') as Q. rewrite !Nat2N.id in Q. exact Q.
    - assert (Ev : Z.even e = true) by (rewrite <- Z.negb_odd, Od; reflexivity). apply Z.even_spec in Ev as [j Hj].
      destruct (one_fall.settle t1 (G mod 4) P hb w (G / 4) (N.of_nat H) (or_intror eq_refl) ltac:(clear - EG Hq Hj DG MG; lia) ltac:(lia) L) as (hb' & w' & G' & f & A & Run).
      + clear - He T U0 EG Hq Hj C4 DG. lia.
      + lia.
      + exists hb', w', G', f. split.
        * match type of A with Reg _ _ _ _ ?a => match goal with |- Reg _ _ _ _ ?b => replace b with a by lia end end. exact A.
        * intros c l' r'. pose proof (Run c l' r') as Q. rewrite Nat2N.id, <- DG in Q. exact Q. }
  destruct Crossing as (hb' & w' & G' & f & (K' & L' & G6 & V') & Run).
  destruct (reg_index (S P) hb' w' K' L') as (s2 & A & F & _). pose proof (UO_reg (S P) _ hb' w' ltac:(lia) K' L' F) as U'.
  pose proof (bOf_UO P s2 ltac:(lia) A) as B. unfold Hblank in EH. unfold Kturn in B.
  change (gterm 0) with 0 in V'.
  assert (Gh : (G' = bOf (S P) s2 + N.of_nat h)%N) by lia.
  pose proof (level_steps P t1 s2 G' l (f + n) r ltac:(lia) (or_intror eq_refl) A ltac:(lia)) as Q. rewrite F, Gh in Q.
  replace (bOf (S P) s2 + N.of_nat h - bOf (S P) s2)%N with (N.of_nat h) in Q by lia. rewrite Nat2N.id in Q. rewrite E0.
  exists (3 + 3 * N.to_nat s2 + (f + n))%nat. split.
  - pose proof (lin3b1_jump.conserve_R 0 (reg hb w) (tc t1 ++ [S0]^^G ++ mk6 ++ [S0]^^H) (f + 0) (reg hb' w') (tc t1 ++ [S0]^^(N.to_nat G'))
      ltac:(intros l0 r0; rewrite !Str_app_assoc; exact (Run 0%nat l0 r0))) as Cq.
    rewrite !length_app, !lpow_length in Cq. cbn [length mk6] in Cq.
    rewrite <- F, rl_enc, len_phiO in Cq. pose proof (UO_formula (S P) t1 (N.to_nat s2) ltac:(rewrite LpN_eq in A; lia)) as U2. rewrite dsum_phiO0 in U2.
    rewrite F_closed. unfold Vreg. rewrite cellsFO, tlen_t1, E0. change (gterm 0) with 0. unfold beta in EH. unfold lin3d14_kappa.e. clear - Cq U2 B Gh EH EG. lia.
  - eapply evstep_progress_trans; [exact (Run n l r)|]. rewrite Gh. exact Q.
Qed.
(* An even offset with P + 4 to spare needs no more than the room for the life that follows. *)
Theorem even_marker P s0 n (e : Z) l (G H : nat) r : (1 <= P)%nat -> (s0 <= 2 * Lp P)%nat -> e <= - Tthr P - Z.of_nat P - 4 -> Z.even e = true ->
  Z.of_nat G = UO P t1 s0 + e -> 0 <= stepm P e H + Uout P ->
  exists k, Z.of_nat (k + 4) = Vreg P n s0 - 3 * e + Fc P /\
    cfgR l n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (ls l [2; 3 + k]%nat) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (stepm P e H + Uout P)) *> r).
Proof.
  intros HP Hs He Ev EG Hh. assert (Od : Z.odd e = false) by (rewrite <- Z.negb_even, Ev; reflexivity).
  assert (EH : Z.of_nat H = Hblank P e 0 (Z.to_nat (stepm P e H + Uout P))).
  { pose proof (nextm_Hblank P e 0 (Z.to_nat (stepm P e H + Uout P))) as E. unfold stepm, nextm in *. lia. }
  pose proof (bOf_UO P 0 ltac:(lia) ltac:(lia)) as B. change (N.to_nat 0) with 0%nat in B. rewrite UO_zero in B. unfold Kturn in B.
  destruct (one_marker P s0 n e l G H (Z.to_nat (stepm P e H + Uout P)) r HP Hs) as (k & Hk & R).
  - split; [lia|]. split; [|rewrite Od; discriminate]. unfold Hblank in EH. change (gterm 0) with 0 in EH.
    rewrite (beta_c1 P), !c1_formula in EH by lia. unfold Tthr, lin3d14_kappa.e in He. clear - EH He B. lia.
  - exact EG.
  - rewrite Od. exact EH.
  - rewrite Od in Hk. exists k. split; [lia|exact R].
Qed.
Theorem comp1 P l0 (e : Z) (H : nat) r : (1 <= P)%nat -> e <= - Tthr P - Z.of_nat P - 4 -> Z.even e = true -> 0 <= Uout P + e -> 0 <= stepm P e H + Uout P ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> mk6 *> [S0]^^H *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + mmem P e]%nat) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + stepm P e H)) *> r).
Proof.
  intros HP He Ev HG Hh. rewrite (Z.add_comm _ (stepm _ _ _)). unfold Uout in HG |- * at 1.
  destruct (even_marker P (2 * Lp P - 2) 2 e l0 (Z.to_nat (UO P t1 (2 * Lp P - 2) + e)) H r HP ltac:(lia) He Ev ltac:(lia) Hh) as (k & Hk & R).
  replace (mmem P e) with k; [exact R|]. pose proof (lin3d26_debris.kap_eq P ltac:(lia)) as K. unfold mmem. lia.
Qed.
(* A SIZE IS LOST. The offset e is above the threshold, so the register of size P = S p meets the marker at an index s of at most P, below the price of a normal word.
   The longer word overflows after s rounds (climb). Its first letter is then an A, because its value is near the top. The overflow leaves a block, and the letters
   behind the A are a word of size P, with any marks. The gap settles it, and it uses up its size. Only value and cells are counted: no word is read. *)
Local Notation q4 n := (4 ^ Z.of_nat n).
Theorem lost_size p s0 n (e : Z) l (G H h : nat) r : let P := S p in (1 <= p)%nat -> 24 * Z.of_nat P + 24 <= 4 ^ Z.of_nat (S P) -> (s0 <= 2 * Lp P)%nat ->
  e < 0 -> e mod 4 = 0 -> 0 <= UO P t1 P + e -> Z.of_nat G = UO P t1 s0 + e -> 8 * Z.of_nat P + 8 <= Z.of_nat H -> Z.of_nat h = stepm P e H - Kturn p + Uout p ->
  exists k, Z.of_nat k = 6 - 3 * e - 3 * c1 P + 2 * 4 ^ Z.of_nat (S P) /\
    cfgR l n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (ls (ls l [2; 6 + (3 * s0 + n)]%nat) [2; k]%nat) 2 (enc (phiO p (2 * Lp p - 2))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros P Hp Big Hs En E4 EP EG HH Eh. pose proof (lin3d18_late.Lp_ge P) as LP.
  destruct (first_contact P t1 P e (or_intror eq_refl) ltac:(lia) En EP) as (s & Bs & Cs & Ds & _).
  assert (E0 : UO P t1 s + e = 0) by (destruct (UO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [q Q]; lia).
  assert (Le : (s <= s0)%nat) by (destruct (Nat.le_gt_cases s s0) as [|Gt]; [assumption|pose proof (lin3d18_late.UO_mono P s0 (s - 1) ltac:(lia) ltac:(lia)); lia]).
  destruct (lin3d18_lock.jump_UO P s0 s 0 l n (mk6 *> [S0]^^H *> r) Le Hs) as (D & ED & J). replace (D + 0)%nat with G in J by lia.
  set (w := blk P (s - 1)). destruct (ew_blk P (s - 1) ltac:(lia)) as [K Iw]. pose proof (blk_len P (s - 1)) as Lw. fold w in K, Iw, Lw.
  assert (F : phiO P s = (2 :: [1] ++ dg w ++ [0])%nat) by (unfold phiO; rewrite (proj2 (Nat.eqb_neq s 0)), (proj2 (Nat.leb_le s (Lp P))) by lia; reflexivity).
  pose proof (UO_reg P s false w ltac:(lia) K Lw ltac:(rewrite F; reflexivity)) as U. cbn [bank] in U.
  assert (C5 : c1 P <= 5 * Z.of_nat P + 4).
  { rewrite c1_formula by lia. unfold SW. pose proof (dsum_dg (blk P (Lp P - 1))) as Q. pose proof (lin3s9_fresh.cellsW_le (blk P (Lp P - 1))) as Q2. rewrite blk_len in Q2. lia. }
  (* s rounds, then the overflow *)
  assert (Ov : cc (s - 1) (w ++ [pC]) = 0%nat /\ cyo (itw (s - 1) (w ++ [pC])) = true).
  { unfold w. rewrite (lin3d18_late.blk_late (s - 1) P) by lia. rewrite <- app_assoc. cbn [app].
    match goal with |- context [pDp :: ?z] => destruct (lin3d18_late.climb (s - 1) z) as [O (z' & Oz & Oc)] end. rewrite O, Oz. split; [reflexivity|exact Oc]. }
  destruct Ov as [O1 O2]. destruct (iter_odd_ovf t1 (or_intror eq_refl) (s - 1) _ O1 O2) as [u Iu].
  replace (S (s - 1)) with s in Iu by lia. set (W := itw s (w ++ [pC])) in *.
  pose proof (itw_law s (w ++ [pC])) as [VW CW]. fold W in VW, CW.
  assert (C1 : cc s (w ++ [pC]) = 1%nat) by (replace s with (S (s - 1)) by lia; rewrite cc_S, O1, O2; reflexivity). rewrite C1 in VW, CW.
  assert (LY : length (w ++ [pC]) = S P) by (rewrite length_app, Lw; cbn [length]; lia).
  assert (LW : length W = S P) by (unfold W; rewrite itw_length; exact LY).
  rewrite LY, Ew_app in VW. rewrite cellsW_app in CW. cbn [length Ew edg cellsW ccl] in VW, CW. change (4 ^ Z.of_nat 1) with 4 in VW.
  pose proof (readW_le s (w ++ [pC])) as Rd. set (u0 := readW s (w ++ [pC])) in *. pose proof (q4S (S P)) as Q4.
  assert (Eu : u = u0).
  { pose proof (iterC_cells _ _ _ _ _ _ Iu) as Q. rewrite !rl_enc in Q. cbn [dsum length] in Q. rewrite !dsum_app, !length_app, !lin3d14_kappa.dg_len', LW, LY in Q. cbn [dsum length] in Q.
    pose proof (dsum_dg W) as Q1. pose proof (dsum_dg (w ++ [pC])) as Q2. rewrite cellsW_app in Q2. cbn [cellsW ccl] in Q2. clear - Q Q1 Q2 CW. lia. }
  subst u. clearbody W. destruct W as [|x w1]; [discriminate|]. cbn [length] in LW. injection LW as L1. pose proof (Ew_ub w1) as Ub. rewrite L1 in Ub.
  cbn [Ew cellsW] in VW, CW. rewrite L1 in VW.
  assert (x = pA) as -> by (destruct x; [reflexivity|exfalso; cbn [edg] in VW; clear - VW Rd Ub U C5 E0 Big Bs Q4 LP En; lia..]).
  cbn [edg ccl] in VW, CW.
  (* the block is shed, and one round of the letters behind the A *)
  pose proof (bridge [0%nat] w1 t1 ltac:(repeat constructor) (or_intror eq_refl)) as Rn. destruct (rnd w1) as [[w2 c2] e2] eqn:E2. destruct (rnd_law _ _ _ _ E2) as (L2 & V2 & C2). rewrite L1 in L2, V2.
  set (r2 := if e2 then 4%nat else 0%nat) in *. assert (R4 : Z.of_nat r2 = 4 * b2z e2) by (unfold r2; destruct e2; reflexivity).
  assert (AL : (addLast c2 [2; 0] = [2; hdd (negb c2)])%nat) by (destruct c2; reflexivity). change (2 :: [0])%nat with [2;0]%nat in Rn. rewrite AL in Rn.
  (* the gap settles the word *)
  destruct (lin3e93_hd0.tailnorm false t1 (hdd (negb c2)) w2 (Forall_inv (lin3e17_word.hdd_le _)) (or_intror eq_refl) ltac:(intros ->; cbn [length] in L2; lia)) as (h2 & Z2 & k & c & Hh & KZ & LZ & VZ & CZ & R2).
  { destruct c2; cbn [negb hdd b2z] in *; [intros _|discriminate]. clear - V2 VW Rd U C5 E0 Big Bs Q4 LP En. destruct e2; cbn [b2z] in *; lia. }
  rewrite L2, bank_4 in VZ. destruct (digit_hdd h2 Hh) as (hb & ->). rewrite bank_4 in VZ. rewrite L2 in LZ, CZ.
  destruct (reg_index P hb Z2 KZ LZ) as (s2 & A & FZ & _). pose proof (UO_reg P _ hb Z2 ltac:(lia) KZ LZ FZ) as U'.
  pose proof (bOf_UO p s2 Hp A) as Bo. fold P in Bo.
  assert (Mu : 2 ^ muZ P = 2 * q4 (S P)) by (rewrite lin3d14_kappa.pow4_pow2; unfold muZ; replace (Z.of_nat (2 * P + 3)) with (2 * Z.of_nat (S P) + 1) by lia; rewrite Z.pow_add_r by lia; lia).
  assert (CA : cA P = 3 * c1 P - 4) by (pose proof (beta_c1 P ltac:(lia)); pose proof (c1_formula P ltac:(lia)); pose proof (c1_formula (S P) ltac:(lia)); unfold cA, lin3d14_kappa.delta; lia).
  rewrite stepm_eq, Mu, CA in Eh.
  assert (EH : H = (u0 + (r2 + (c + N.to_nat (bOf P s2 + N.of_nat h)%N)))%nat) by (clear - Eh Bo U' VZ V2 VW U E0 R4 Q4; destruct c2; cbn [negb bank b2z] in *; lia).
  exists (6 + 3 * N.to_nat s2 + (3 * k + 2))%nat. split.
  - pose proof (lin3b1_jump.conserve_R 0 _ (tc t1 ++ [S0]^^c) (3 * k + 0) _ (tc t1) ltac:(intros l0 r0; rewrite !Str_app_assoc; exact (R2 l0 0%nat r0))) as Q.
    rewrite !length_app, !lpow_length in Q. cbn [length] in Q. change (rl (rin false [hdd hb] Z2)) with (rl (reg hb Z2)) in Q.
    change (rl (rin false [hdd (negb c2)] w2)) with (rl (enc (2 :: hdd (negb c2) :: dg w2 ++ [0])%nat)) in Q. rewrite <- FZ, !rl_enc, len_phiO in Q.
    pose proof (UO_formula P t1 (N.to_nat s2) ltac:(rewrite LpN_eq in A; lia)) as U2. rewrite dsum_phiO0 in U2. pose proof (dsum_dg w2) as D2. pose proof (c1_formula P ltac:(lia)) as Cf.
    cbn [dsum length] in Q. rewrite dsum_app, length_app, lin3d14_kappa.dg_len', L2 in Q. cbn [dsum length] in Q.
    clear - Q U2 D2 Cf U' VZ V2 VW CW C2 U E0 Iw Q4 Bs. destruct C2 as [(-> & _ & C2)|(-> & _ & C2)]; destruct c2; cbn [negb hdd bank b2z b2n] in *; lia.
  - eapply evstep_progress_trans; [exact J|]. rewrite F, lin3c3_train.t1_g0_pair, EH, zeros_add.
    pose proof (iterC_steps _ _ _ _ _ _ l (3 * (s0 - s) + n) 0 ([S0]^^(r2 + (c + N.to_nat (bOf P s2 + N.of_nat h)%N)) *> r) Iu) as I. rewrite Nat.add_0_r in I. cbn [lpow Str_app] in I.
    eapply evstep_progress_trans; [exact I|]. eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l _ _ (lin3d18_late.round_22 _ t1))|].
    rewrite zeros_add, (zeros_add c). change (enc (1 :: 0 :: dg (pA :: w1) ++ [0])%nat) with (T1 :: T0 :: T1 :: T0 :: enc (dg w1 ++ [0]%nat)).
    eapply progress_trans; [exact (shedT_sound l _ (T0 :: enc (dg w1 ++ [0]%nat)) _ t1 t1 r2 _ Rn)|]. rewrite lin3d26_debris.shed_base_ls.
    replace (3 + (3 + (3 * s + (3 * (s0 - s) + n))))%nat with (6 + (3 * s0 + n))%nat by lia.
    eapply evstep_progress_trans; [exact (R2 _ 2%nat _)|].
    pose proof (level_steps p t1 s2 (bOf P s2 + N.of_nat h)%N (ls l [2; 6 + (3 * s0 + n)]%nat) (3 * k + 2) r Hp (or_intror eq_refl) A ltac:(fold P; lia)) as Q. fold P in Q. rewrite FZ in Q.
    replace (bOf P s2 + N.of_nat h - bOf P s2)%N with (N.of_nat h) in Q by lia. rewrite Nat2N.id in Q. exact Q.
Qed.
Lemma Lp_wide p : (3 <= p)%nat -> (64 * p <= Lp p + 107)%nat.
Proof. destruct p as [|[|[|k]]]; try lia. intros _. pose proof (lin3d18_late.Lp_ge k). change (Lp (S (S (S k)))) with (4 * (4 * (4 * Lp k + 1) + 1) + 1)%nat. lia. Qed.
