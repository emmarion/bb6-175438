From L3 Require Import b2_to_d1_level2 c2_to_c9_glue c4_to_e30_gen d25_to_s5_absorb d27_to_d36_late e21_to_e196_balance e22_to_e57_ev e25_to_e67_next
 e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e76_ev r_to_t_count d18_to_d26_hand
 e29_to_e55_aoff e54_to_e90_res.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e16_child lin3r_rules lin3r_round lin3k_phi lin3e36_deb lin3e55_off.
Import lin3e71_step lin3e16_child lin3r_rules lin3r_round lin3t_round lin3k_phi lin3s7_blk lin3e23_body lin3e23_seq lin3e25_body lin3e65_const
 lin3e69_lci lin3e69_size lin3e69_seq lin3e36_deb lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e76_gap.
Import lin3e56_memo lin3e63_step lin3e67_lock lin3e67_step lin3e72_num lin3e74_cyc lin3e69_stop lin3e76_num lin3e76_gap lin3e36_res lin3e29_first
 lin3e84_level.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Import lin3e35_kap lin3e16_res lin3e70_step.
Section Defs.
Variables (m0 : nat) (l : Lv).
Local Notation stopM := (stopM (Nat.even m0) l).
Local Notation stopQ := (stopQ (Nat.even m0) l).
Local Notation stopG := (stopG (Nat.even m0) l).
(* THE LAST VISIT. The register before the stop is a visit of the counter: visit k at an odd level, visit k + 1 at an even
   one. Its counter x enters its price with the factor visitC: at an even level it has a letter more and a marker less. *)
Definition visitC : Z := if Nat.even m0 then 4 else 1.
Definition lastJ : nat := if Nat.even m0 then S (kOf l) else kOf l.
Definition lastV : Z := visitV m0 l lastJ.
Definition lastA : Z := lastV - visitC * (Z.of_N (visitX m0 lastJ) - 24 * LN_ (lp l - 1) - 8) + 8 * LN_ (lp l - 1) + 10.
(* The gap behind the train at the stop is what the table of the level leaves for the row of the last visit. *)
Definition stopF : N := Z.to_N (EvEF stopM stopQ stopG - landY m0 + 6 + (lastA - stopA (Nat.even m0) l)).
Definition stopY : Z := EvEF stopM stopQ stopG - (Z.of_N stopF - 4).
(* The word that the register of the stop leaves on the left side, and the cells that stand under it. *)
Definition stopW : list ps := let q := (2 * lp l + 5)%nat in
  snd (lin3e55_aoff.pushed [] (N.to_nat (stopF - lin3e55_aoff.settle q)) (lin3e55_aoff.landed q (EvEF stopM stopQ stopG + 4 - Z.of_N (lin3e55_aoff.settle q)))).
Definition stopC : Z := cntE stopM stopQ stopG + Z.of_N stopF + 6 - Z.of_N (cellsW stopW).
Definition stopBase : side := ls 0inf (map N.to_nat (levelTail m0 l) ++ lin3d24_leftend.KA).
Definition stopStack : side := ls stopBase (lin3k_phi.stk (1 :: lin3k_phi.dg stopW)%nat ++ [O; Z.to_nat stopC]).
End Defs.
Section Value.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation b := (Nat.even m0).
Local Notation c := (visitC m0).
Local Notation P := (4 ^ Z.of_nat (lp l)).
Local Notation W := (16 ^ Z.of_nat (lastJ m0 l)).
Local Notation X := (Z.of_N (visitX m0 (lastJ m0 l))).
Local Notation V := (EvEF (stopM (Nat.even m0) l) (stopQ (Nat.even m0) l) (stopG (Nat.even m0) l)).
Lemma odd_of : b = false -> Nat.odd m0 = true.
Proof using. unfold Nat.odd. intros ->. reflexivity. Qed.
Lemma Lm_P : 3 * LN_ (p - 1) + 1 = P.
Proof using Hm HL.
  pose proof (P4_L m0 l Hm HL) as E. pose proof (LN_S (p - 1)) as S1. pose proof (lev_pa m0 l Hm HL). pose proof (lev_am m0 l Hm HL).
  replace (S (p - 1)) with p in S1 by lia. lia.
Qed.
(* At an even level the last visit is the register that leaves the two tokens. *)
Lemma last_even : b = true -> aF (S (S p)) (p - 1) (G1E p k (lgA l) (lgB l)) = lastA m0 l /\
  EvEF (S (S p)) (p - 1) (G1E p k (lgA l) (lgB l)) = lastV m0 l.
Proof using Hm HL.
  intro E. pose proof (even_ge2 m0 Hm E) as H2. pose proof (a1_val m0 l H2 E HL) as A1. destruct (terminal_prices m0 l H2 E HL) as [V1 _].
  unfold lastA, lastV, lastJ, visitC. rewrite E. split; [|exact V1]. lia.
Qed.
(* THE LAST MARKER. From the last visit to the stop the train has one marker more. This multiplies the value by 16 and the
   count behind it by 4, up to terms that depend on the level only. *)
Theorem last_turn : c * V = c * (16 * lastV m0 l + 76) + 32 * (P * (960 * a + 312)) /\
  stopA b l - V = 4 * (lastA m0 l - lastV m0 l) + 240 * a + 56.
Proof using Hm HL.
  pose proof Lm_P as LP. destruct b eqn:E.
  - pose proof (even_ge2 m0 Hm E) as H2. pose proof (a1_val m0 l H2 E HL) as A1. destruct (terminal_prices m0 l H2 E HL) as [_ V2].
    pose proof (visit_zA m0 l Hm HL k) as X1. destruct (last_even E) as [EA EV]. rewrite EA, EV in A1. rewrite EV in V2.
    rewrite (aE_val m0 l H2 E HL). cbn [stopM stopQ stopG]. unfold visitC. rewrite E. split; lia.
  - pose proof (aS_val m0 l Hm HL) as EA. pose proof (T_val m0 l Hm HL) as T.
    pose proof (EvEF_sq p (stopG false l)) as SQ. pose proof (visit_price m0 l Hm HL k) as VP. pose proof (visit_zA m0 l Hm HL k) as X1.
    pose proof (xs15 m0 l Hm HL k) as Xk. pose proof (xs15 m0 l Hm HL (S k)) as Xs. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Xs by lia.
    fold (visitX m0 k) in Xk. fold (visitX m0 (S k)) in Xs. pose proof (P4_L m0 l Hm HL) as L4.
    unfold stopA. cbn [stopM stopQ stopG] in *. unfold lastA, lastV, lastJ, visitC. rewrite E.
    assert (X4 : 4 * lin3e22_fam.freshPrice (S p) (GsF p k (lgA l) (lgB l)) = 16 * Z.of_N (visitX m0 k) - 960 * a - 312) by lia.
    split; [|rewrite EA; lia]. replace (1920 * P * lin3e22_fam.freshPrice (S p) (GsF p k (lgA l) (lgB l)))
      with (480 * (P * (16 * Z.of_N (visitX m0 k) - 960 * a - 312))) in SQ by (rewrite <- X4; ring). clear - SQ VP. lia.
Qed.
(* The sizes: the price of the last visit in the powers of the level. *)
Lemma last_size : (c = 1 \/ c = 4) /\ c * P = 16 * ((3 * a + 1) * W) /\ 15 * X = 480 * ((3 * a + 1) * W) + 348 * W + 960 * a + 312 /\
  1 <= W /\ 256 * W <= P /\ 5 <= a /\ 768 * a <= P /\ 1000000 <= P.
Proof using Hm HL.
  destruct (base_room m0 l Hm HL) as [R A5]. pose proof (P4_L m0 l Hm HL). pose proof (P4_big m0 l Hm HL).
  assert (W1 : 1 <= W) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (EP : c * P = 16 * ((3 * a + 1) * W)).
  { rewrite (pw_i m0 l Hm HL). destruct (kOf_par m0 l Hm HL) as [Po Pe]. unfold lastJ, visitC. destruct b eqn:E.
    - specialize (Pe eq_refl). change 4 with (4 ^ 1) at 1. change 16 with (4 ^ 2). rewrite <- !Z.pow_add_r by lia. f_equal. lia.
    - specialize (Po (odd_of E)). change 16 with (4 ^ 2). rewrite Z.mul_1_l, <- Z.pow_add_r by lia. f_equal. lia. }
  assert (C : c = 1 /\ 16 <= 3 * a + 1 \/ c = 4 /\ 64 <= 3 * a + 1).
  { unfold visitC. destruct b eqn:E; [right|left; lia]. pose proof (proj2 (lvE_pa m0 l (even_ge2 m0 Hm E) E HL)). lia. }
  split; [lia|]. split; [exact EP|]. split; [unfold visitX; rewrite (xs15 m0 l Hm HL); ring|]. split; [exact W1|].
  split; [|lia]. destruct C as [[C A]|[C A]]; rewrite C in EP; pose proof (Z.mul_le_mono_nonneg_r _ _ W ltac:(lia) A); lia.
Qed.
Lemma last_count : P <= lastA m0 l - lastV m0 l <= 38 * P.
Proof using Hm HL.
  destruct last_size as (C & EP & X15 & W1 & WP & A5 & AP & P6). pose proof Lm_P as LP.
  unfold lastA. destruct C as [C|C]; rewrite C in *; lia.
Qed.
Lemma stop_gap : Z.of_N (stopF m0 l) = lastA m0 l - (stopA b l - V) - landY m0 + 6 /\ 1000 * P <= Z.of_N (stopF m0 l).
Proof using Hm HL.
  destruct last_turn as [_ T]. destruct last_size as (C & EP & X15 & W1 & WP & A5 & AP & P6).
  pose proof (visit_price m0 l Hm HL (lastJ m0 l)) as VP. rewrite (Q_P4 m0 l Hm HL) in VP. fold (lastV m0 l) in VP.
  assert (PX : P * (480 * X) <= P * (4000 * P)) by (apply Z.mul_le_mono_nonneg_l; [lia|destruct C as [C|C]; rewrite C in *; lia]).
  assert (PP : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; lia).
  pose proof last_count as AV.
  unfold stopF, landY. lia.
Qed.
Lemma lastA_cap : lastA m0 l <= 300 * (P * P).
Proof using Hm HL.
  destruct last_size as (C & EP & X15 & W1 & WP & A5 & AP & P6).
  pose proof (visit_price m0 l Hm HL (lastJ m0 l)) as VP. rewrite (Q_P4 m0 l Hm HL) in VP. fold (lastV m0 l) in VP.
  assert (0 <= P * X) by (apply Z.mul_nonneg_nonneg; lia). pose proof (Z.mul_le_mono_nonneg_r _ _ P ltac:(lia) P6).
  pose proof last_count. lia.
Qed.
(* The register of the stop reads the growth of the input since the last visit. *)
Theorem stop_growth : stopY m0 l = stopA b l - lastA m0 l + landY m0 - 2.
Proof using Hm HL. unfold stopY. rewrite (proj1 stop_gap). lia. Qed.
Theorem stop_val : 15 * stopY m0 l = 480 * (128 - 30 * c) * (P * P) + (480 - 90 * c) * P - 348 * (480 * (P * W) + 3 * c * W)
  - (960 * a + 312) * (120 * (c - 1) * P + 3 * c - 5).
Proof using Hm HL.
  rewrite stop_growth. destruct last_turn as [V1 A1]. destruct last_size as (C & EP & X15 & _). pose proof Lm_P as LP.
  pose proof (visit_price m0 l Hm HL (lastJ m0 l)) as VP. rewrite (Q_P4 m0 l Hm HL) in VP. fold (lastV m0 l) in VP.
  assert (PX : 15 * (P * X) = P * (30 * (c * P) + 348 * W + 960 * a + 312)).
  { replace (15 * (P * X)) with (P * (15 * X)) by ring. f_equal. lia. }
  unfold lastA in *. unfold landY. destruct C as [C|C]; rewrite C in *; lia.
Qed.
Theorem stop_range : (if b then 145 else 3072) * (P * P) <= stopY m0 l <= (if b then 512 else 3200) * (P * P).
Proof using Hm HL.
  pose proof stop_val as Y. destruct last_size as (_ & _ & _ & W1 & WP & A5 & AP & P6).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) WP). pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) AP).
  assert (0 <= P * W) by (apply Z.mul_nonneg_nonneg; lia). assert (0 <= P * a) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (Z.mul_le_mono_nonneg_r _ _ P ltac:(lia) P6).
  unfold visitC in Y. destruct b; lia.
Qed.
Lemma stop_mod : stopY m0 l mod 4 = 0.
Proof using Hm HL.
  pose proof stop_val as Y. destruct last_size as (C & _).
  assert (P4 : exists q, P = 4 * q) by (exists (4 ^ Z.of_nat (p - 1)); rewrite <- lin3c1_entry.p4S; do 2 f_equal; pose proof (lev_pa m0 l Hm HL); pose proof (lev_am m0 l Hm HL); lia).
  destruct P4 as [q Eq]. rewrite Eq in Y at 3. destruct C as [C|C]; rewrite C in Y; lia.
Qed.
(* The register of the stop meets the frozen word behind its gap and leaves the word stopW on the left side, whatever its letters are. *)
Theorem stop_pass : length (stopW m0 l) = (2 * p + 6)%nat /\ lin3c1_entry.Ew (stopW m0 l) = 4 * stopY m0 l + 4 /\ 0 <= stopC m0 l /\ forall l0 R,
  cfgR l0 2 (enc (phiO (stopM b l) (lin3d44_partial.fresh (stopM b l)))) (tc t1 *> [S0]^^(N.to_nat (stopG b l)) *>
    lin3d25_train.train lin3d28_dd.Long (stopQ b l) (N.to_nat (stopF m0 l)) (lin3m2_ahalf.WOv (S (2 * p + 3)) *> [S0]^^(debc (2 * p + 3)) *> R)) -[tm]->+
  cfgR (ls l0 (lin3k_phi.stk (1 :: lin3k_phi.dg (stopW m0 l))%nat ++ [O; Z.to_nat (stopC m0 l)])) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) R.
Proof using Hm HL.
  destruct (level_stop m0 l Hm HL) as (CX & _). destruct stop_gap as [_ F41]. pose proof (stop_width b l) as Wd.
  assert (Y0 : 0 < stopY m0 l) by (pose proof stop_range; pose proof (P4_big m0 l Hm HL); destruct b; nia).
  pose proof (fun l0 R => arrives _ _ _ (stopF m0 l) CX l0 (lin3m2_ahalf.WOv (S (2 * p + 3)) *> [S0]^^(debc (2 * p + 3)) *> R)) as At.
  unfold arrivesF in At. replace (stopM b l + stopQ b l + 3)%nat with (2 * p + 5)%nat in At by lia.
  assert (P1 : (1 <= 2 * p + 3)%nat) by lia. unfold stopC, stopW, stopY in *. cbv zeta in *. set (V := EvEF _ _ _) in *. set (B := cntE _ _ _) in *. set (F := stopF m0 l) in *.
  assert (V4 : V mod 4 = 0) by apply EvEF_4.
  assert (S0 : Z.of_N (lin3e55_aoff.settle (2 * p + 5)) + 8 <= 1000 * P) by (pose proof (Z.pow_gt_lin_r 4 (Z.of_nat p) ltac:(lia) ltac:(lia)); pose proof (P4_big m0 l Hm HL); unfold lin3e55_aoff.settle; lia).
  set (s := lin3e55_aoff.settle (2 * p + 5)) in *.
  pose proof (fun l0 R => lin3e55_aoff.lands (2 * p + 5) F V B l0 _ _ ltac:(clear - F41 S0; lia) ltac:(clear - F41 S0 Y0; lia) V4 (At l0 R)) as G. cbv zeta in G. fold s in G.
  set (W := lin3e55_aoff.landed _ _) in *. destruct (G 0inf 0inf) as (LW & EW & _).
  pose proof (lin3e55_aoff.push (2 * p + 3) [] W (N.to_nat (F - s)) P1 eq_refl ltac:(intros E; rewrite E in LW; cbn in LW; lia)) as Q.
  unfold lin3e82_word.Eh in Q. cbn [length lin3e82_word.hv] in Q. specialize (Q ltac:(lia)).
  destruct (lin3e55_aoff.pushed [] _ W) as [Hd U]. destruct Q as (_ & L0 & LU & EU & C & Run). destruct Hd; [|discriminate L0]. cbn [snd length lin3e82_word.hv app] in *.
  split; [lia|]. split; [lia|].
  destruct (G 0inf 0inf) as (_ & _ & n0 & N0 & _). split; [lia|]. intros l0 R. destruct (G l0 R) as (_ & _ & n & N & Go).
  eapply evstep_progress_trans; [exact Go|]. replace (Z.to_nat _) with (3 + (3 * lin3e93_hd0.reads (N.to_nat (F - s) / 4) W + n))%nat by lia. exact (Run l0 n R).
Qed.
End Value.
Section First.
Variables (m0 : nat) (l : Lv).
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation P0 := (P0K ka).
Local Notation u j := (visitU m0 l (S j)).
Local Notation J := (listEnd ka).
Local Notation kb := (map N.to_nat (lTkB l)).
Lemma WOv_mem X : lin3m2_ahalf.WOv (2 * p + 4) *> X = lin3c2_coll.D7 (lin3c2_phi.Vpl (S P0)) X.
Proof.
  rewrite (P0K_real m0 l Hm HL), lin3e16_child.WOv_D7.
  replace (2*p+4)%nat with (S (2*p+3)) by lia. reflexivity.
Qed.
Lemma Fin_memR gs R : Fin R -> Fin (memR P0 4 gs R).
Proof. intro H. induction gs as [|g gs IH]; [exact H|]. cbn [memR]. rewrite <- WOv_mem. apply Fin_pow, Fin_app, (Fin_pow 4), IH. Qed.
Lemma list_k : (J <= k <= S J)%nat.
Proof. rewrite (list_end m0 l Hm HL). pose proof (kOf_ge2 m0 l Hm HL). destruct (Nat.even m0); lia. Qed.
Lemma cycle_at i : (i < k)%nat ->
  CycOK p gAn gBn (Z.to_nat (lNA l)) i (xqN ka i) (u i) /\
  FbN p gAn gBn i (xqN ka i) = Z.to_N (visitFb m0 l (S i)) /\ n3 p gAn gBn i (xqN ka i) = Z.to_nat (visitN m0 l (S i)) /\ lin3e22_fam.gOf p (xqN ka i) (u i) = 0.
Proof.
  intro Hi. pose proof list_k.
  assert (G : lin3e22_fam.gOf p (xqN ka i) (u i) = 0).
  { pose proof (visit_pos m0 l Hm HL i (proj1 (list_fits m0 l Hm HL i) ltac:(lia))) as V.
    rewrite (gOf_val m0 l Hm HL). change (lin3e22_fam.EvEOf p (xqN ka i)) with (visitV m0 l (S i)). unfold visitU. lia. }
  destruct (cyc_ok m0 l Hm HL i (u i) Hi (eq_ind_r (Z.le 0) (Z.le_refl 0) G)) as (C1 & C2 & C3). auto.
Qed.
Hypothesis St : lvSt l.
(* VISIT j. It reads its own blanks. What lies behind them is the list so far, and the next gap of the list stands in front of it. *)
Local Notation gaps n := (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 n))).
Local Notation visit j T := (SA p KAc gAn gBn j (u j) ([S0]^^4 *> T)).
Lemma to_visit gs R i : (i <= J)%nat -> Fin R -> visit O (memR P0 4 gs R) -[tm]->* visit i (memR P0 4 (gaps i ++ gs) R).
Proof.
  pose proof St as (KA & KB & MA & MB). destruct (level_num _ _ HL) as (Hp & _). pose proof list_k.
  intros Hi HR. induction i as [|i IH]; [apply evstep_refl|]. destruct (cycle_at i ltac:(lia)) as (C & F & _ & G).
  eapply evstep_trans; [exact (IH ltac:(lia))|]. apply progress_evstep.
  pose proof (cycle_runF p Hp KAc kb gAn gBn (Z.to_nat (lNA l)) KA KB i (xqN ka i) (u i) _ (Fin_pow 4 _ (Fin_memR (gaps i ++ gs) R HR)) MA MB C) as Step.
  rewrite F, G, (visit_free m0 l Hm HL (S i) Hi), SA_split, lpow_add, Str_app_assoc, WOv_mem in Step.
  rewrite seq_S, rev_app_distr. exact Step.
Qed.
(* The last visit overflows. Its row of lastA - 2 blanks stands in front of the list of the level. *)
Theorem last_row gs R : Fin R -> visit O (memR P0 4 gs R) -[tm]->+
  lin3d38_level0.Barr0 (lin3s3_ret.returned (map N.to_nat (levelTail m0 l)) ([S0]^^(Z.to_nat (lastA m0 l - 2)) *> lin3m2_ahalf.WOv (2*p+4) *> [S0]^^4 *> memR P0 4 (gaps J ++ gs) R)).
Proof.
  intro HR. eapply evstep_progress_trans; [exact (to_visit gs R J (le_n J) HR)|]. generalize (memR P0 4 (gaps J ++ gs) R). intro T.
  destruct (level_num _ _ HL) as (Hp & _). pose proof (kOf_ge2 m0 l Hm HL) as K2. pose proof St as (KA & _).
  rewrite (list_end m0 l Hm HL). destruct (Nat.even m0) eqn:E.
  - pose proof (even_ge2 m0 Hm E) as H2. rewrite (even_shape m0 l H2 E HL), <- (proj1 (last_even m0 l Hm HL E)).
    exact (even_visit m0 l H2 E HL (u k) 0 ([S0]^^4 *> T) St (g1_law m0 l H2 E HL)).
  - destruct (cycle_at (k - 1) ltac:(lia)) as (C & _ & N3 & G). set (v := u (k - 1)%nat) in *.
    pose proof (cycle_row p Hp KAc gAn gBn (Z.to_nat (lNA l)) KA (k - 1) (xqN ka (k - 1)) v ([S0]^^4 *> T) C) as W.
    cbn [stepTail]. rewrite (tail_shape m0 l HL (kOf_aff m0 l Hm HL)). rewrite G in W.
    replace (S (k - 1)) with k in W by lia. rewrite N3 in W.
    replace (S (k - 1)) with k in W by lia. replace (visitN m0 l k) with (lastA m0 l - 2) in W; [exact W|].
    pose proof (Lm_P m0 l Hm HL). pose proof (P4_L m0 l Hm HL). unfold visitN, lastA, lastV, lastJ, visitC. rewrite E. lia.
Qed.
(* THE STOP. The row of the last visit turns to the register of the stop, as in the table, and this register passes the list. *)
Theorem stop_real gs R : Fin R -> visit O (memR P0 4 gs R) -[tm]->+
  cfgR (stopStack m0 l) 2 (enc (phiO P0 (2*Lp P0-2))) (memR P0 4 (gaps J ++ gs) R).
Proof.
  intro HR.
  destruct (stop_gap m0 l Hm HL) as [EF F41].
  assert (Hcc : debc (2 * p + 3) = 4%nat) by (rewrite <- (P0K_real m0 l Hm HL); exact (debc_K ka ltac:(lia))).
  assert (A2 : 2 <= lastA m0 l).
  { pose proof (proj2 (last_turn m0 l Hm HL)). pose proof (last_size m0 l Hm HL). pose proof (last_count m0 l Hm HL). unfold landY in EF. lia. }
  eapply progress_trans; [exact (last_row gs R HR)|].
  eapply evstep_progress_trans.
  - apply (level_turns m0 l Hm HL St (lastA m0 l) A2); [fold (stopA (Nat.even m0) l); lia|].
    apply Fin_app, (Fin_pow 4), Fin_memR, HR.
  - destruct (stop_pass m0 l Hm HL) as (_ & _ & _ & Run). specialize (Run (stopBase m0 l) (memR P0 4 (gaps J ++ gs) R)).
    rewrite Hcc in Run. replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite (P0K_real m0 l Hm HL) in *. exact Run.
Qed.
End First.
