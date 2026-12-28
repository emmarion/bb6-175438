From L3 Require Import d27_to_d36_late e22_to_e57_ev e25_to_e67_next e63_to_e72_lev e72_climb_to_climb e72_to_e76_num e74_to_e76_ev.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3s7_blk.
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
  unfold oW. pose proof (Tv_CD (S r)) as A0. rewrite Tv_app, rp_len, p4_2.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *.
  change (Tv [pC; pB; pB]) with 104. lia.
Qed.
Lemma oV_ok r : gdb (pB :: oV r) = true /\ length (oV r) = (2 * r + 3)%nat /\ oW r = [pC] ++ pB :: oV r.
Proof.
  split; [|split; [|reflexivity]].
  - unfold oV. cbn [app]. cbn [gdb]. pose proof (gdb_rpCD (S r) [] eq_refl) as G. rewrite app_nil_r in G. rewrite G. reflexivity.
  - unfold oV. rewrite length_app, rp_len. cbn [length]. lia.
Qed.
Local Open Scope Z_scope.
Lemma EvES15 p T : 15 * EvES p T = 65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T - 76.
Proof.
  unfold EvES. destruct (p16m1 p) as [X E]. rewrite E. set (B := 4 ^ Z.of_nat p).
  replace (65536 * (15 * X + 1) - 1920 * B * T - 76) with ((65536 * X - 128 * B * T + 4364) * 15) by ring.
  rewrite Z.div_mul by lia. ring.
Qed.
Lemma and9' (b1 b2 b3 b4 b5 b6 b7 b8 b9 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 = true.
Proof. intros. subst. reflexivity. Qed.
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
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation P := (4 ^ Z.of_nat (lp l)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Local Notation Gs := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation FbV := (EvEK (lp l) (xqN (m0 + 2) (Nat.pred (kOf l))) - 24 * LN_ (lp l)
                       - 12 * zA (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)) - 1976 * aL m0 - 588).
Lemma atomsO : P = 48 * (a * E) + 16 * E /\ 1 <= E /\ 256 * E <= P /\ 5 <= a /\ a <= P /\ 0 <= a * E.
Proof.
  destruct (pw_k m0 l Hm HN HL) as [PK _]. specialize (PK Ho). pose proof (P4_L m0 l Hm HN HL) as PL.
  pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= E) by (apply (Z.pow_le_mono_r 16 0); lia).
  replace ((3 * a + 1) * E) with (3 * (a * E) + E) in PK by ring.
  assert (AE5 : 5 * E <= a * E) by (apply mul_ge5; lia).
  assert (AE1 : a <= a * E) by (apply mul_ge1; lia).
  set (ae := a * E) in *. set (e := E) in *. set (pp := P) in *. clearbody ae e pp. lia.
Qed.
Theorem Yo_val g : Z.of_N g = FbV ->
  15 * YsZ p K Gs g = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624.
Proof.
  intro Eg. pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  unfold YsZ. rewrite Z.mul_sub_distr_l, EvES15, (T_val m0 l Hm HN HL), Eg.
  pose proof (EV15 m0 l Hm HN HL (Nat.pred k)) as E0. pose proof (xz15 m0 l Hm HN HL (Nat.pred k)) as X. cbv beta in E0.
  destruct (z_closed m0 l Hm HN HL k) as [ZK _]. destruct (z_closed m0 l Hm HN HL (Nat.pred k)) as [ZP _].
  pose proof (P4_L m0 l Hm HN HL) as PL. destruct atomsO as (A1 & _).
  assert (EE : E = 16 * 16 ^ Z.of_nat (Nat.pred k)).
  { replace (Z.of_nat k) with (Z.succ (Z.of_nat (Nat.pred k))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (E16 : 16 ^ Z.of_nat p = P * P).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  rewrite E16. set (F := 16 ^ Z.of_nat (Nat.pred k)) in *.
  set (xk := xZ p c K gA gB (Nat.pred k)) in *. set (zk := zA p c gA gB k) in *. set (zp := zA p c gA gB (Nat.pred k)) in *.
  set (ev := EvEK p (xqN (m0 + 2) (Nat.pred k))) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * (a * E)) in ZK by ring.
  replace (- (3312 + 5760 * a) * F) with (- 3312 * F - 5760 * (a * F)) in ZP by ring.
  replace ((13248 + 23040 * a) * F) with (13248 * F + 23040 * (a * F)) in X by ring.
  assert (AF : a * E = 16 * (a * F)) by (rewrite EE; ring).
  assert (HX : 15 * (P * xk) = 13248 * (P * F) + 23040 * (P * (a * F)) + 960 * (P * a) + 312 * P).
  { replace (15 * (P * xk)) with (P * (15 * xk)) by ring. rewrite X. ring. }
  assert (HZ : 15 * (P * zk) = - 3312 * (P * E) - 5760 * (P * (a * E)) - 678 * P - 2310 * (P * a)).
  { replace (15 * (P * zk)) with (P * (15 * zk)) by ring. rewrite ZK. ring. }
  assert (HP1 : P * P = 48 * (P * (a * E)) + 16 * (P * E)).
  { replace (P * P) with (P * (48 * (a * E) + 16 * E)) by (rewrite <- A1; ring). ring. }
  assert (HA2 : P * (a * E) = 16 * (P * (a * F))) by (rewrite AF; ring).
  assert (HE2 : P * E = 16 * (P * F)) by (rewrite EE; ring).
  replace (1920 * P * (- zk - 138 * a - 42 + 2)) with (- 1920 * (P * zk) - 264960 * (P * a) - 76800 * P) by ring.
  set (pxk := P * xk) in *. set (pzk := P * zk) in *. set (pp := P * P) in *. set (pe := P * E) in *. set (pf := P * F) in *.
  set (pae := P * (a * E)) in *. set (paf := P * (a * F)) in *. set (pa := P * a) in *. set (ae := a * E) in *. set (af := a * F) in *.
  set (p1 := P) in *. set (e1 := E) in *. set (ll := L) in *. set (aa := a) in *.
  clearbody pxk pzk pp pe pf pae paf pa ae af p1 e1 ll aa F xk zk zp ev. clear - E0 ZP PL A1 EE E16 AF HX HZ HP1 HA2 HE2;lia.
Qed.
Theorem passO g : Z.of_N g = FbV -> (5 <= g)%N -> passB1 p (m0 + 5) K Gs g = true.
Proof.
  intros Eg G5. pose proof (Yo_val g Eg) as Y15. destruct atomsO as (A1 & E1 & A3 & A5 & A6 & A7).
  destruct (kOf_par m0 l Hm HN HL) as [KP _]. specialize (KP Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof Ho as Ho'. apply Nat.odd_spec in Ho'. destruct Ho' as [r0 Er0]. set (r := S r0). assert (Em : (S m0 = 2 * r)%nat) by (unfold r; lia).
  assert (ER : 16 ^ Z.of_nat r = 3 * a + 1).
  { rewrite A4. change 16 with (4 ^ 2). rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  destruct (oV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (WS2 : (4 * N.of_nat (2 * p + 5) + 7 <= 4 ^ N.of_nat (m0 + 5))%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_add, N2Z.inj_mul, p4_NZ, nat_N_Z.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) by (clear; lia).
    rewrite Z.pow_add_r, <- A4 by (clear; lia). change (4 ^ 4) with 256. cbn [Z.of_N]. clear - Pa Am. lia. }
  assert (P1 : 256 <= P) by (clear - A3 E1; lia).
  assert (M1 : 256 * (P * E) <= P * P).
  { replace (256 * (P * E)) with (P * (256 * E)) by ring. apply Z.mul_le_mono_nonneg_l; [clear - P1; lia | exact A3]. }
  assert (M2 : 256 * P <= P * P).
  { replace (256 * P) with (P * 256) by ring. apply Z.mul_le_mono_nonneg_l; [clear - P1; lia | exact P1]. }
  assert (M3 : 0 <= P * E) by (apply Z.mul_nonneg_nonneg; clear - P1 E1; lia).
  set (Y := YsZ p K Gs g) in *.
  assert (HY0 : 0 <= Y).
  { set (pp := P * P) in *. set (pe := P * E) in *. set (p1 := P) in *. set (e1 := E) in *. clearbody pp pe p1 e1 Y. clear - Y15 M1 M2 M3 A3 E1 A5 A6 P1. lia. }
  assert (HY1 : Y < 4 ^ Z.of_nat (S (2 * p + 5))).
  { replace (Z.of_nat (S (2 * p + 5))) with (Z.of_nat p + Z.of_nat p + 6) by (clear; lia). rewrite !Z.pow_add_r by (clear; lia). change (4 ^ 6) with 4096.
    replace (P * P * 4096) with (4096 * (P * P)) by ring.
    set (pp := P * P) in *. set (pe := P * E) in *. set (p1 := P) in *. set (e1 := E) in *. clearbody pp pe p1 e1 Y. clear - Y15 M1 M2 M3 A3 E1 A5 A6 P1. lia. }
  assert (HC : (Z.to_N Y mod 4 ^ N.of_nat (S (2 * r + 5)))%N = Tv (oW r)).
  { apply cong_mod; [exact HY0 | apply oW_len |].
    pose proof (oW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 5)) = 4096 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 5))) with (2 * Z.of_nat r + 6) by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2) with 16. change (4 ^ 6) with 4096. ring. }
    replace (15 * (Y - Z.of_N (Tv (oW r)))) with
      (P * (47040 * P - 167040 * E + 390) + (- 261) * (4 * E) + (-6) * 4 ^ Z.of_nat (S (2 * r + 5))).
    2: { rewrite EP, ER. replace (P * (47040 * P - 167040 * E + 390)) with (47040 * (P * P) - 167040 * (P * E) + 390 * P) by ring.
         rewrite ER in HT. set (TV := Z.of_N (Tv (oW r))) in *.
         set (pp := P * P) in *. set (pe := P * E) in *. set (p1 := P) in *. set (e1 := E) in *. set (aa := a) in *.
         clearbody TV pp pe p1 e1 aa Y. clear - Y15 HT. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em KP Pa Am. lia.
    - apply Z.divide_mul_r. rewrite p16_4.
      replace (4 * 4 ^ Z.of_nat (2 * k)) with (4 ^ Z.of_nat (S (2 * k))) by (rewrite (Nat2Z.inj_succ (2 * k)), Z.pow_succ_r by (clear; lia); reflexivity).
      apply p4_dvd. clear - Em KP Pa Am. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  assert (Hx4 : (Z.to_N Y mod 4)%N = 0%N).
  { pose proof (mod_pow_le (Z.to_N Y) 1 (S (2 * r + 5)) ltac:(clear; lia)) as H4. rewrite HC in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
    rewrite <- H4. apply Tv_mod4. }
  assert (Hn2 : (S (length (oV r)) <= 2 * r + 5)%nat) by (rewrite LV; clear; lia).
  rewrite EW in HC.
  destruct (win_mod _ _ _ _ _ HC Hn2 NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  assert (E5 : (m0 + 5)%nat = S (2 * r + 3)) by (clear - Em; lia).
  rewrite E5. unfold passB1. cbv zeta. fold Y. apply and9'.
  - apply Z.leb_le. exact HY0.
  - apply N.eqb_eq. exact Hx4.
  - apply N.ltb_lt. apply N2Z.inj_lt. rewrite Z2N.id, p4_Z by exact HY0. exact HY1.
  - reflexivity.
  - apply Nat.leb_le. clear - Em KP Pa Am. lia.
  - exact WD.
  - rewrite WL. exact OB.
  - apply N.leb_le. rewrite <- E5. exact WS2.
  - apply N.leb_le. exact G5.
Qed.
End RealO.
#[local] Unset Default Proof Using.
