(* Every child of an overflowed parent lives if its value Y at the parent satisfies 15 Y < 44 * 4^(P+1) and Y = 0 or 3 <= Y, for 12 <= P (child_lives).
   The child touches the frozen word behind the parent like any other object (touchE), which leaves the train of gaps 6 Lp P, ..., 6 Lp 1, 6.
   It falls through this train by the same theorem as a merge (one_fall.long_fall), only with the tail tE: its price at the first gap is 6 * 4^(P+1) - 2 Y. *)
From Coq Require Import List Arith NArith ZArith Bool Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e12_to_e12_place c2_to_c9_glue c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb e17_to_e54_endl e19_to_e29_pass
 e35_to_e702_origin e50_to_e54_e3end e54_to_e90_res e22_aend_to_aend one_fall e9_to_e16_pi r_to_t_count lin3c1_entry.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3c1_entry lin3s7_blk lin3e15_psi lin3e16_child lin3e82_word lin3e35_kap.
Import ListNotations.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s7_blk lin3r13_psi lin3e15_psi lin3e16_child lin3e17_any
 lin3e82_word lin3e93_hd0 lin3zg_touch lin3e35_cst lin3e35_kap lin3d28_dd lin3e16_pi lin3e51_wake lin3e51_wakef lin3d25_train lin3c2_phi lin3e9_unit
 lin3e17_word.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Notation q4 n := (4 ^ Z.of_nat n).
Ltac need K := match type of K with ?A -> _ => let h := fresh in assert (h : A); [|specialize (K h); clear h] end.

Lemma q4_lin h : (4 <= h)%nat -> 16 * (4 * Z.of_nat h + 11) <= q4 (S h).
Proof. induction 1 as [|h H IH]; [vm_compute; discriminate|]. rewrite p4S. lia. Qed.
(* The cells the overflowed parent takes from its child, in the blanks a frozen word needs. *)
Lemma debc_gen P : (1 <= P)%nat -> Z.of_nat (debc P) = 3 + Z.of_N (kapG 3 P) - Z.of_N (kapG 2 P).
Proof.
  intro HP. pose proof (lin3c1_entry.Lp_ge5 P HP) as L5.
  assert (K : forall c, (c <= Lp P)%nat -> kapG (N.of_nat c) P = cellsW (blk P (Lp P - c))).
  { intros c Hc. unfold kapG. rewrite <- blkN_eq. do 2 f_equal. rewrite LpN_eq. lia. }
  change 3%N with (N.of_nat 3). change 2%N with (N.of_nat 2). rewrite !K by lia.
  unfold debc. rewrite lin3m3_child.entryWord_eq. unfold Vpl, WP. rewrite (WP_split P HP). cbn [dg pdig app].
  change (1 :: 0 :: dg (blk P (Lp P - 2)) ++ [0])%nat with ([1;0] ++ dg (blk P (Lp P - 2)) ++ [0])%nat.
  rewrite (dsweep_dig [1;0]%nat _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)).
  destruct (rnd_blk P (Lp P - 2) ltac:(lia)) as [e He]. rewrite He.
  destruct (rnd_law _ _ _ _ He) as (_ & _ & C). unfold predw in C. destruct (Nat.eqb_spec (Lp P - 2) 0); [lia|].
  replace (Lp P - 2 - 1)%nat with (Lp P - 3)%nat in C by lia. cbn [b2n] in C.
  destruct C as [(-> & _ & C)|(-> & _ & C)]; lia.
Qed.
Lemma room_child P : (1 <= P)%nat -> Z.of_nat (debc P) + U16 P + Z.of_nat (rl (Tp :: T1 :: fzr P)) = 8 * Z.of_nat (Lp P) + 4 * Z.of_nat P + 16.
Proof.
  intro HP. pose proof (lin3c1_entry.Lp_ge5 P HP) as L5. rewrite (debc_gen P HP), (U16_gen P HP), LpN_eq, fzr_eq, rl_enc, lin3d14_kappa.len_phiO. unfold phiO.
  destruct (Nat.eqb_spec (2 * Lp P - 1) 0); [lia|]. destruct (Nat.leb_spec (2 * Lp P - 1) (Lp P)); [lia|].
  cbn [dsum]. rewrite lin3d14_kappa.dsum_app. cbn [dsum]. pose proof (lin3d14_kappa.dsum_dg (blk P (2 * Lp P - 1 - Lp P - 1))) as D.
  assert (K : kapG 2 P = cellsW (blk P (2 * Lp P - 1 - Lp P - 1))) by (unfold kapG; rewrite <- blkN_eq; do 2 f_equal; rewrite LpN_eq; lia).
  rewrite K. lia.
Qed.
(* The child reaches its first gap: a register of width P + 1 whose price there is 6 * 4^(P+1) - 2 Y. *)
Lemma child_first P rho gbc Y : (4 <= P)%nat -> (rho < LpN (S P))%N ->
  Y = psi (FE (S P) tE) rho - Z.of_N gbc + 4 * Z.of_nat (S P) + 8 -> Y = 0 \/ 3 <= Y -> 15 * Y < 44 * q4 (S P) ->
  exists hb w c k, Reg (S P) hb w (N.of_nat (6 * Lp P - c)) (6 * q4 (S P) - 2 * Y) /\ (c + 6 <= 6 * Lp P)%nat /\
    forall l n G g r, Z.of_nat G + 4 = Z.of_nat (debc P) + U16 P + Z.of_nat g ->
      cfgR l n (enc (phiEN (S P) rho)) (tc tE *> [S0]^^(N.to_nat gbc) *> lin3m2_ahalf.WOv (S P) *> [S0]^^G *> r) -[tm]->+
      cfgR l (k + n) (reg hb w) (tc tE *> [S0]^^(6 * Lp P - c) *> train Short P g r).
Proof.
  intros HP Hr EY Y0 Y1. assert (Yp : 0 <= Y) by lia. revert Y0. set (W := blkN (S P) rho).
  assert (Ok : okG W) by (apply blk_okG; exact Hr). assert (LW : length W = S P) by apply blkN_length.
  assert (IW : idx W = rho) by (apply idx_blkN; exact Hr).
  pose proof (lin3e29_pass.psiE_G (S P) W Ok LW) as EW. rewrite IW in EW.
  destruct (lin3c1_entry.Ew_mod4 W) as [a Ea]. pose proof (q4_lin P HP) as Q4. pose proof (p4pos (S P)) as QP.
  set (b := N.to_nat (gbc mod 4)). set (m := N.to_nat (gbc / 4)). assert (Eg : N.to_nat gbc = (4 * m + b)%nat) by (unfold b, m; lia).
  assert (B3 : (b <= 3)%nat) by (unfold b; lia). assert (NE : W <> []) by (intros Z0; rewrite Z0 in LW; discriminate).
  destruct (jump_any false tE [] m W (Forall_nil _) (or_introl eq_refl) NE ltac:(lia)) as (j & EX & LX & _ & _ & RJ).
  set (X := itw j W) in *. rewrite LW in LX. assert (EX' : Ew X = Y + Z.of_nat b) by lia.
  intro Y0. assert (EO : 2 * oE b <= Ew X) by (destruct (lin3c1_entry.Ew_mod4 X) as [x Ex]; destruct b as [|[|b']]; cbn [oE]; lia).
  clear Y0.
  assert (Six : 6 * Z.of_nat (Lp P) = 2 * q4 (S P) - 2) by (pose proof (LpN_Z6 P) as Z0; rewrite LpN_eq, nat_N_Z in Z0; exact Z0).
  assert (Big : 4 * (Z.of_nat (lin3e90_pair.passes (S P)) + 1) + 32 * Z.of_nat (S P) + 18 <= 2 * q4 (S P) - 2).
  { clear - HP. unfold lin3e90_pair.passes. induction HP as [|P H IH]; [vm_compute; discriminate|]. rewrite (p4S (S P)). lia. }
  set (N0 := (8 * Lp P + 4 * P + 12 - rl (Tp :: T1 :: fzr P))%nat). pose proof (room_child P ltac:(lia)) as Room.
  assert (Rl : (rl (Tp :: T1 :: fzr P) <= 9 * P + 13)%nat) by (rewrite fzr_eq; apply lin3e12_fall.clO_le).
  assert (EN : (N0 + rl (Tp :: T1 :: fzr P) = 8 * Lp P + 4 * P + 12)%nat) by (unfold N0; pose proof (lin3d18_late.Lp_ge P); lia).
  destruct (touchE b _ _ _ B3 (touch_wakes b _ _ _ _ B3 (proj1 (frozen_life P N0 0 EN))) [] X eq_refl)
    as (Hd & Z & k & c & H1 & LH & OkZ & LZ & EZ & Hc & RT); cbn [length hv] in *; rewrite ?LX in *; [lia|exact EO|lia|lia|]. rewrite Nat.add_0_r in LZ, LH.
  assert (exists hb, Hd = [hdd hb]) as (hb & ->) by (destruct (hok_cases Hd H1) as [->|[->| ->]]; [discriminate LH|exists true|exists false]; reflexivity).
  assert (Run : forall l n G0 g r, Z.of_nat G0 + 4 = Z.of_nat (debc P) + U16 P + Z.of_nat g ->
      cfgR l n (enc (phiEN (S P) rho)) (tc tE *> [S0]^^(N.to_nat gbc) *> lin3m2_ahalf.WOv (S P) *> [S0]^^G0 *> r) -[tm]->+
      cfgR l (3 * k + 3 * j + n) (reg hb Z) (tc tE *> [S0]^^(6 * Lp P - c) *> train Short P g r)).
  { intros l n G0 g r HG. replace G0 with (N0 + 0 + g)%nat by (clear - HG EN Room; lia). rewrite (zeros_add (N0 + 0)), Eg, zeros_add.
    eapply evstep_progress_trans; [exact (RJ l n _)|]. fold X. unfold lin3m2_ahalf.WOv. rewrite Str_app_assoc, <- rs_flat, (lin3e58_eb.wov_fzB P _ ltac:(lia)).
    replace (3 * k + 3 * j + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact (RT l _ _). }
  assert (Cp : (c + 6 <= 6 * Lp P)%nat) by (clear - Hc Big Six; lia).
  exists hb, Z, c, (3 * k + 3 * j)%nat. split.
  { split; [exact OkZ|]. split; [exact LZ|]. split; [lia|].
    assert (B : bank hb (S P) = q4 (S (S P)) * (1 - Z.of_nat (hdd hb))) by (destruct hb; cbn [hdd bank]; lia). rewrite B.
    unfold Eh in EZ. cbn [hv] in EZ. rewrite LZ, LX in EZ. clear - EZ EX' Six Hc B3 Cp. rewrite (p4S (S P)) in *. lia. }
  split; [exact Cp|exact Run].
Qed.
(* The units that the whole child leaves on its way are the cells it takes: no part of its run is needed. *)
Lemma child_cells P rho gbc t i c : (4 <= P)%nat -> 0 <= c ->
  (forall l n G g r, Z.of_nat G + 4 = Z.of_nat (debc P) + U16 P + c + Z.of_nat g ->
    cfgR l n (enc (phiEN (S P) rho)) (tc tE *> [S0]^^(N.to_nat gbc) *> lin3m2_ahalf.WOv (S P) *> [S0]^^G *> r) -[tm]->+
    cfgR l (i + n) (enc (phiON (2 * P + 3) t)) (tc t1 *> [S0]^^g *> r)) ->
  3 * (Z.of_nat i + cO (2 * P + 3) t) = 3 * cE (S P) rho + 3 * Z.of_N gbc + 3 * c + 2 * FF P + 12 * Z.of_nat P + 43.
Proof.
  intros HP C0 Run. pose proof (room_child P ltac:(lia)) as Room. pose proof (U16_nonneg P) as U. set (G := Z.to_nat (Z.of_nat (debc P) + U16 P + c - 4)).
  pose proof (lin3b1_jump.conserve_R 0 (enc (phiEN (S P) rho)) (tc tE ++ [S0]^^(N.to_nat gbc) ++ lin3m2_ahalf.WOv (S P) ++ [S0]^^G) (i + 0)
      (enc (phiON (2 * P + 3) t)) (tc t1)) as K.
  need K. { intros l r. rewrite !Str_app_assoc. apply progress_evstep. refine (Run l 0%nat G 0%nat r _). unfold G. lia. }
  assert (LV : (length (lin3m2_ahalf.WOv (S P)) = 6 + rl (Tp :: T1 :: fzr P))%nat).
  { clear - HP. unfold lin3m2_ahalf.WOv. rewrite length_app, flat_len. fold (WP (S P)). unfold WP. rewrite (WP_split P ltac:(lia)), fzr_eq, !rl_enc. unfold phiO.
    pose proof (lin3c1_entry.Lp_ge5 P ltac:(lia)). destruct (Nat.eqb_spec (2 * Lp P - 1) 0); [lia|]. destruct (Nat.leb_spec (2 * Lp P - 1) (Lp P)); [lia|].
    replace (2 * Lp P - 1 - Lp P - 1)%nat with (Lp P - 2)%nat by lia. cbn [dg pdig app dsum length]. lia. }
  rewrite !length_app, !lpow_length, LV in K. cbn [length tc] in K. pose proof (LpN_Z6 P) as Six. rewrite LpN_eq, nat_N_Z in Six.
  unfold FF. replace (P + 2)%nat with (S (S P)) by lia. rewrite (p4S (S P)). unfold cO, cE, G in *. lia.
Qed.
(* The law of the child: it lives as soon as its value Y in front of the overflowed parent is below 44/15 of 4^(P+1).
   Behind the first gap its price leaves 8/15 of the train exactly under this bound. *)
Theorem child_lives P rho gbc : (12 <= P)%nat -> (rho < LpN (S P))%N ->
  let Y := psi (FE (S P) tE) rho - Z.of_N gbc + 4 * Z.of_nat (S P) + 8 in Y = 0 \/ 3 <= Y -> 15 * Y < 44 * q4 (S P) ->
  exists t inc c, Child P rho gbc t inc c.
Proof.
  intros HP Hr Y Y0 Y1.
  destruct (child_first P rho gbc Y ltac:(lia) Hr eq_refl Y0 Y1) as (hb & w & c & k0 & R & Hc & Run).
  assert (Yp : 0 <= Y) by lia. clear Y0. pose proof (LpN_Z6 P) as L6. pose proof (q4_lin P ltac:(lia)) as Ql. pose proof (p4S P) as QS.
  assert (LP : Z.of_nat (6 * Lp P) = 2 * q4 (S P) - 2) by (rewrite LpN_eq, nat_N_Z in L6; lia).
  set (gap := (6 * Lp P - c)%nat) in *. pose proof R as (Kw & Lw & HG & EV). rewrite N2Z.inj_sub, nat_N_Z in EV by lia.
  destruct (proj2 (long_fall P (S P) hb w (N.of_nat gap) (6 * q4 (S P) - 2 * Y) ltac:(lia) ltac:(lia) ltac:(exists (3 * q4 (S P) - Y); ring) ltac:(lia) R))
    as (b & W & d & e & KW & LW & Cd & VW & _ & Fall). replace (S P + P + 2)%nat with (2 * P + 3)%nat in * by (clear; lia).
  destruct (reg_index _ b W KW LW) as (t & Ht & Rt & Vt). pose proof (lin3e22_aend.fall_price P (6 * q4 (S P) - 2 * Y)) as V.
  assert (Run2 : forall l n G g r, Z.of_nat G + 4 = Z.of_nat (debc P) + U16 P + Z.of_N (N.of_nat d) + Z.of_nat g ->
    cfgR l n (enc (phiEN (S P) rho)) (tc tE *> [S0]^^(N.to_nat gbc) *> lin3m2_ahalf.WOv (S P) *> [S0]^^G *> r) -[tm]->+
    cfgR l (e + k0 + n) (enc (phiON (2 * P + 3) t)) (tc t1 *> [S0]^^g *> r)).
  { intros l n G0 g0 r Room. rewrite <- Nat.add_assoc, <- lin3d31_orbit.phiO_N, Rt. eapply progress_evstep_trans; [exact (Run l n G0 (d + g0)%nat r ltac:(lia))|].
    unfold train. rewrite zeros_add. pose proof (Fall l (k0 + n)%nat ([S0]^^g0 *> r)) as F. rewrite Nat2N.id in F. exact F. }
  exists t, (N.of_nat (e + k0)), (N.of_nat d). split; [exact Ht|]. split; [lia|]. split; [rewrite Nat2N.id; exact Run2|]. split.
  - unfold FF. replace (P + 2)%nat with (S (S P)) by (clear; lia). rewrite !p4S in *. unfold Y in V, VW. clear - V Vt VW. rewrite Vt.
    replace (Z.of_nat (2 * P + 3)) with (2 * Z.of_nat P + 3) by (clear; lia). rewrite nat_N_Z, Z.pow_2_r. lia.
  - rewrite nat_N_Z. exact (child_cells P rho gbc t (e + k0) (Z.of_N (N.of_nat d)) ltac:(clear - HP; lia) ltac:(lia) Run2).
Qed.
(* Both callers enter at the same potential. Only the run of the child and the bound on its output are needed to resume the parent. *)
Definition child_at (P : nat) (Yg : N) : Prop :=
  forall rho gbc, (rho <= LpN (S P) - 1)%N ->
  Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2 ->
  exists t inc c, Child P rho gbc t inc c.
Lemma child_at_lives P Yg : (12 <= P)%nat -> (5 <= Yg)%N -> 15 * (Z.of_N Yg - 2) < 44 * q4 (S P) -> child_at P Yg.
Proof. intros HP Y0 Y1 rho gbc Hr E. pose proof (LpN_pos (S P)). apply child_lives; [exact HP|lia|cbv zeta; lia|cbv zeta; lia]. Qed.
