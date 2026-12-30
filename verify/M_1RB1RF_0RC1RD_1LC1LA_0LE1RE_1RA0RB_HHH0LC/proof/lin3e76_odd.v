From L3 Require Import d27_to_d36_late e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e63_to_e72_lev e72_climb_to_climb e72_to_e76_num e74_to_e76_ev.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3s7_blk lin3e76_gap.
Import lin3e36_res lin3e76_gap.
Import lin3k_phi lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_tp lin3e65_lock lin3e69_lci lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e29_chain lin3e29_first.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition oW (r : nat) : list ps := [pC; pB; pB] ++ rp pC pD (S r).
Definition oV (r : nat) : list ps := [pB] ++ rp pC pD (S r).
Lemma oW_len r : length (oW r) = (2 * r + 5)%nat.
Proof. unfold oW. rewrite length_app, rp_len. cbn [length]. lia. Qed.
Lemma oW_Tv r : 15 * Tv (oW r) + 16 = 25216 * 16 ^ N.of_nat r.
Proof.
  change (oW r) with ([pC; pB; pB; pC; pD] ++ rp pC pD r).
  rewrite <- (app_nil_r (rp pC pD r)), <- (N.add_0_r (25216 * _)). apply pair_Tv; reflexivity.
Qed.
Lemma oV_ok r : gdb (pB :: oV r) = true /\ length (oV r) = (2 * r + 3)%nat /\ oW r = [pC] ++ pB :: oV r.
Proof.
  split; [|split; [|reflexivity]].
  - unfold oV. cbn [app]. cbn [gdb]. pose proof (gdb_pair pC pD (S r) [] eq_refl eq_refl) as G. rewrite app_nil_r in G. rewrite G. reflexivity.
  - unfold oV. rewrite length_app, rp_len. cbn [length]. lia.
Qed.
Local Open Scope Z_scope.
Lemma EvES15 p T : 15 * EvES p T = 65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T - 76.
Proof.
  unfold EvES. destruct (lin3e22_fam.p16_mod p) as [X E]. rewrite E. lia.
Qed.
#[local] Set Default Proof Using "All".
Section RealO.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation P := (4 ^ Z.of_nat (lp l)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Local Notation Gs := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Lemma atomsO : P = 48 * (a * E) + 16 * E /\ 1 <= E /\ 256 * E <= P /\ 5 <= a /\ a <= P.
Proof.
  destruct (pw_k m0 l Hm HN HL) as [PK _]. specialize (PK Ho). pose proof (P4_L m0 l Hm HN HL) as PL.
  pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= E) by (apply (Z.pow_le_mono_r 16 0); lia).
  pose proof (mul_ge5 a E ltac:(lia) ltac:(lia)). destruct (base_room m0 l Hm HN HL). lia.
Qed.
(* On the odd route the unspent part of 4096 times the square of
   the scale is exactly the argument of the last pass. *)
Lemma Yo_gap g : Z.of_N g = visitFb m0 l k ->
  YsZ p K Gs g = 4096 * (P * P) - Z.of_N (GK (m0+2) k) - 6 * Z.of_nat p - 20.
Proof.
  intro Eg. destruct (visit_ready m0 l Hm HN HL k _ ltac:(lia) (Z.le_refl _)) as [_ G].
  rewrite <- Eg, N2Z.id, (gK_val m0 l Hm HN HL) in G.
  assert (T : Z.of_N (visitX m0 (S k)) = 4 * (TsZ p K Gs + 2)).
  { rewrite (visit_last m0 l Hm HN HL), (T_val m0 l Hm HN HL). lia. }
  pose proof (visit_price m0 l Hm HN HL (S k)) as V.
  rewrite T in V. change (visitV m0 l (S k)) with (EvEK p (xqN (m0+2) k)) in V.
  pose proof (EvES15 p (TsZ p K Gs + 2)). pose proof (Q_P4 m0 l Hm HN HL). unfold YsZ. lia.
Qed.
Theorem Yo_val g : Z.of_N g = visitFb m0 l k ->
  15 * YsZ p K Gs g = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624.
Proof.
  intro Eg. rewrite (Yo_gap g Eg). pose proof (GK_val m0 l Hm HN HL k) as G.
  destruct atomsO as [A _]. pose proof (lev_pa m0 l Hm HN HL).
  assert (D : (1440 * a + 828) * E = 30 * P + 348 * E) by lia. rewrite D in G. lia.
Qed.
Lemma Yodd_range Y :
  15 * Y = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624 ->
  3072 * (P * P) <= Y <= 3200 * (P * P).
Proof.
  intro Y15. destruct atomsO as (_ & E1 & A3 & A5 & A6).
  assert (256 * (P * E) <= P * P) by nia.
  assert (256 * P <= P * P) by nia.
  assert (0 <= P * E) by nia. lia.
Qed.
Lemma Yodd_word Y :
  15 * Y = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624 ->
  exists r, (S m0 = 2 * r)%nat /\ passWord (2 * p + 4) Y pA (oW r).
Proof.
  intro Y15.
  destruct (kOf_par m0 l Hm HN HL) as [KP _]. specialize (KP Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  pose proof Ho as Ho'. apply Nat.odd_spec in Ho'. destruct Ho' as [r0 Er0]. set (r := S r0). assert (Em : (S m0 = 2 * r)%nat) by (unfold r; lia).
  assert (ER : (16 ^ Z.of_nat r = 3 * a + 1)%Z).
  { rewrite A4. change 16%Z with (4 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  pose proof (Yodd_range _ Y15) as YR.
  assert (B : 3 * 4 ^ Z.of_nat (2 * p + 5) <= Y < 4 * 4 ^ Z.of_nat (2 * p + 5)).
  { rewrite double_power. clear - YR. lia. }
  assert (HY0 : 0 <= Y) by (clear - B; pose proof (Z.pow_nonneg 4 (Z.of_nat (2 * p + 5)) ltac:(lia)); lia).
  assert (HC : (Z.to_N Y mod 4 ^ N.of_nat (S (2 * r + 5)))%N = Tv (oW r)).
  { apply cong_mod; [exact HY0 | apply oW_len |].
    pose proof (oW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : (4 ^ Z.of_nat (S (2 * r + 5)) = 4096 * 16 ^ Z.of_nat r)%Z).
    { replace (Z.of_nat (S (2 * r + 5))) with (2 * Z.of_nat r + 6)%Z by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2)%Z with 16%Z. change (4 ^ 6)%Z with 4096%Z. ring. }
    replace (15 * (Y - Z.of_N (Tv (oW r))))%Z with
      (P * (47040 * P - 167040 * E + 390) + (- 261) * (4 * E) + (-6) * 4 ^ Z.of_nat (S (2 * r + 5)))%Z.
    2: { rewrite EP, ER. replace (P * (47040 * P - 167040 * E + 390))%Z with (47040 * (P * P) - 167040 * (P * E) + 390 * P)%Z by ring.
         rewrite ER in HT. clear - Y15 HT. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em KP Pa Am K2. lia.
    - apply Z.divide_mul_r. rewrite p16_4.
      replace (4 * 4 ^ Z.of_nat (2 * k))%Z with (4 ^ Z.of_nat (S (2 * k)))%Z by (rewrite (Nat2Z.inj_succ (2 * k)), Z.pow_succ_r by (clear; lia); reflexivity).
      apply p4_dvd. clear - Em KP Pa Am K2. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  destruct (oV_ok r) as (GV & _ & EW). exists r. split; [exact Em|].
  eapply passWord_read; [reflexivity| |apply oW_len| | |exact HC].
  - rewrite EW. apply NF_app. split; [repeat constructor|exact (proj1 (gdb_ok _ GV))].
  - clear - Em KP Pa Am K2. lia.
  - replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
    exact B.
Qed.
Theorem passO g : Z.of_N g = visitFb m0 l k -> (5 <= g)%N -> passB1 p (m0 + 5) K Gs g = true.
Proof.
  intros Eg G5. destruct (Yodd_word _ (Yo_val g Eg)) as (r & Em & R).
  destruct (oV_ok r) as (G & L & E). rewrite E in R.
  destruct (win_size m0 l Hm HN HL) as [W _]. unfold passB1.
  replace (2 * p + 5)%nat with (S (2 * p + 4)) in W |- * by lia.
  exact (passWord_ok _ (m0 + 5) _ _ _ _ _ g R G ltac:(discriminate) ltac:(lia) W G5).
Qed.
End RealO.
#[local] Unset Default Proof Using.
