From L3 Require lin3e19_can lin3e22_aend lin3r20_jumpc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_ddj lin3e23_seq lin3e65_const lin3e69_lci lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e70_chk lin3e55_chk lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e76_stop lin3e71_step lin3e15_cross lin3e9_unit lin3e77_real lin3e95_spec lin3e95_odd.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shp_rpCD_B n : shp 1 (rp pC pD n ++ [pB]) = rp pA pC n ++ [pB] /\ lastlo 1 (rp pC pD n ++ [pB]) = 1.
Proof. induction n as [|n [IH1 IH2]]; [split; reflexivity|]. cbn [rp app shp lastlo plo phi_ lin3e17_ddj.mkp]. rewrite IH1, IH2. split; reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section EvenSpec.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation a := (aL m0).
Local Notation u := (4 ^ Z.of_nat (lp l - 1))%Z.
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1))%Z.
Local Notation G1 Fb := (G1F (lp l) (ost2 (oE l Fb))).
Local Notation F2 Fb := (Fb2F (lp l) (ost3 (oE l Fb))).
Local Notation Y Fb := (YF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb)))).
Theorem Yeven_val Fb : FbReal m0 l Fb ->
  (15 * Y Fb = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184)%Z.
Proof.
  intro HF. destruct (even_out_val m0 l Hm He HR Fb HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EY & E1 & E2 & Ez & EL & _).
  rewrite EY.
  set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *.
  set (e1 := EvEF (S (S p)) (p - 1) (G1E p c k gA gB)) in *. set (e2 := EvEF (S (S p)) p (G2E p c k gA gB)) in *.
  set (zz := zA p c gA gB k) in *. set (lm := LN_ (p - 1)) in *. clearbody uu uf ua u1 ff e1 e2 zz lm. lia.
Qed.
Theorem wJ_even Fb : FbReal m0 l Fb -> exists r M, m0 = 2 * r /\ NF M /\ length M + (2 * r + 6) = 2 * p + 4 /\
  wJF (S (S p)) p (G1 Fb) (F2 Fb) = pD :: M ++ yW r /\ Z.of_N (Tv (wJF (S (S p)) p (G1 Fb) (F2 Fb))) = Y Fb.
Proof.
  intro HF. pose proof HR as (_ & HN & HL & _). pose proof (Yeven_val Fb HF) as Y15.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & _). destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & _ & B8 & B9).
  destruct (win_size m0 l Hm He HN HL) as [WS WP]. destruct (atoms m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & A7 & A8 & _).
  destruct (yV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  set (Yv := Y Fb) in *.
  assert (HY0 : (0 <= Yv)%Z).
  { set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *. set (aa := a) in *. clearbody uu uf ua u1 ff aa Yv. clear - Y15 B1 B2 B3 B4 B5 B6 B8 B9 A7 A8. lia. }
  assert (EPP : (4 ^ Z.of_nat (2 * p + 5) = 16384 * (u * u))%Z).
  { replace (Z.of_nat (2 * p + 5)) with (Z.of_nat (p - 1) + Z.of_nat (p - 1) + 7)%Z by (clear - WP; lia). rewrite !Z.pow_add_r by (clear; lia). change (4 ^ 7)%Z with 16384%Z. ring. }
  assert (HY1 : (Yv < 4 ^ Z.of_nat (2 * p + 5))%Z).
  { rewrite EPP. set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *. set (aa := a) in *. clearbody uu uf ua u1 ff aa Yv. clear - Y15 B1 B2 B3 B4 B5 B6 B8 B9 A7 A8. lia. }
  assert (HC : (Z.to_N Yv mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (yW r)).
  { apply cong_mod; [exact HY0 | apply yW_len |].
    pose proof (yW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : (4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r)%Z).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7)%Z by (clear; lia). rewrite Z.pow_add_r, Z.pow_mul_r by (clear; lia). change (4 ^ 2)%Z with 16%Z. change (4 ^ 7)%Z with 16384%Z. ring. }
    replace (15 * (Yv - Z.of_N (Tv (yW r))))%Z with
      (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800) + (- 1069056) * Fk + (-6) * 4 ^ Z.of_nat (S (2 * r + 6)))%Z.
    2: { rewrite EP. replace (u * (61440 * u - 171048960 * Fk - 1382400 * a - 448800))%Z
           with (61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u)%Z by ring.
         set (X := (16 ^ Z.of_nat r)%Z) in *. set (TV := Z.of_N (Tv (yW r))) in *.
         set (uu := (u * u)%Z) in *. set (uf := (u * Fk)%Z) in *. set (ua := (u * a)%Z) in *. set (u1 := u) in *. set (ff := Fk) in *. set (aa := a) in *.
         clearbody X TV uu uf ua u1 ff aa Yv. clear - Y15 HT A4. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|].
    - apply Z.divide_mul_l. apply p4_dvd. clear - Em Hr Ek Ht Kp WP. lia.
    - apply Z.divide_mul_r. rewrite p16_4. apply p4_dvd. clear - Em Hr Ek Ht Kp WP. lia.
    - apply Z.divide_mul_r. apply Z.divide_refl. }
  assert (NW : NF (yW r)) by (rewrite EW; apply NF_app; split; [repeat constructor | exact NV]).
  assert (Hsz : (2 * r + 6 <= 2 * p + 4)%nat) by (clear - Em Hr Ek Ht Kp WP; lia).
  destruct (lin3e19_can.lowW_hi (2 * p + 4 - (2 * r + 6)) (2 * r + 6) (Z.to_N Yv)) as [M EM].
  replace (2 * p + 4 - (2 * r + 6) + (2 * r + 6))%nat with (2 * p + 4)%nat in EM by (clear - Hsz; lia).
  assert (Elow : lowW (Z.to_N Yv) (2 * r + 6) = yW r).
  { rewrite (lin3r20_jumpc.lowW_mod (Z.to_N Yv) (2 * r + 6)), HC. exact (lowW_eq (2 * r + 6) [] (yW r) NW (yW_len r)). }
  rewrite Elow in EM.
  exists r, M. split; [exact Em|].
  assert (NM : NF M).
  { pose proof (lin3r20_jumpc.NF_lowW (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM in H. apply NF_app in H. tauto. }
  split; [exact NM|]. split; [|split].
  - pose proof (lowW_length (Z.to_N Yv) (2 * p + 4)) as H. rewrite EM, length_app, yW_len in H. exact H.
  - unfold wJF. fold Yv. replace (S (S p) + p + 3)%nat with (S (2 * p + 4)) by (clear; lia). rewrite lowW_S, EM. f_equal.
    replace (S (2 * p + 4)) with (2 * p + 5)%nat by (clear; lia).
    rewrite div0; [reflexivity|].
    apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by exact HY0. exact HY1.
  - unfold wJF. fold Yv. replace (S (S p) + p + 3)%nat with (2 * p + 5)%nat by (clear; lia).
    pose proof (lin3r20_jumpc.Tv_lowW (Z.to_N Yv) (2 * p + 5)) as H.
    assert (Hx4 : (Z.to_N Yv mod 4)%N = 0%N).
    { pose proof (mod_pow_le (Z.to_N Yv) 1 (S (2 * r + 6)) ltac:(clear; lia)) as H4. rewrite HC in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
      rewrite <- H4. apply Tv_mod4. }
    rewrite Hx4, N.add_0_r in H. rewrite H, N.mod_small; [apply Z2N.id; exact HY0|].
    apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by exact HY0. rewrite Nat2Z.inj_succ, Z.pow_succ_r by (clear; lia).
    pose proof (Z.pow_nonneg 4 (Z.of_nat (2 * p + 5)) ltac:(clear; lia)) as Hnn. clear - HY1 Hnn. lia.
Qed.
Definition ZfE (Fb : N) : list ps := shp 1 (tl (wJF (S (S p)) p (G1 Fb) (F2 Fb))) ++ [pB].
Theorem spec_even Fb : FbReal m0 l Fb ->
  specE l Fb = Some ((FO (S (S p) + p + 3) tE, stOf (S (S p) + p + 3) true (idx (ZfE Fb)),
                      Z.to_N (cntF (S (S p)) p (G1 Fb) (F2 Fb)) + 3), 4)%N /\
  okG (ZfE Fb) /\ (1 <= idx (ZfE Fb))%N /\ length (ZfE Fb) = 2 * p + 5 /\ NF (ZfE Fb) /\
  (Ev (ZfE Fb) = 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y Fb)%Z /\
  lin3s7_blk.cellsW (ZfE Fb) = (lin3s7_blk.cellsW (wJF (S (S p)) p (G1 Fb) (F2 Fb)) + 1)%N.
Proof.
  intro HF. pose proof HR as (_ & HN & HL & _).
  destruct (wJ_even Fb HF) as (r & M & Em & NM & LM & EJ & ETv).
  destruct (win_size m0 l Hm He HN HL) as [WS WP].
  destruct (yV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & _).
  assert (NW : NF (yW r)) by (rewrite EW; apply NF_app; split; [repeat constructor | exact NV]).
  set (d := lastlo 1 M).
  destruct (shp_rpCD_B r) as [S1 S2].
  assert (Esh : shp 1 (M ++ yW r) = (shp 1 M ++ [lin3e17_ddj.mkp d 0]) ++ ([pC; pD; pC; pC] ++ rp pA pC r ++ [pB])).
  { rewrite lin3e22_aend.shp_app. fold d. unfold yW. cbn [app shp plo phi_ rp]. rewrite S1.
    rewrite <- !app_assoc. cbn [app]. reflexivity. }
  assert (Ela : lastlo 1 (M ++ yW r) = 1).
  { rewrite lin3e22_aend.lastlo_app. fold d. unfold yW. cbn [app lastlo plo rp]. exact S2. }
  destruct (okGS_rpAC r [pB; pB] 21%N 4%N eq_refl) as (s1 & E1).
  set (L := LpN (2 * r + length [pB; pB])) in *. pose proof (LpN_pos (2 * r + length [pB; pB])) as HLp. fold L in HLp.
  set (L1 := (4 * L + 1)%N). set (L2 := (4 * L1 + 1)%N). set (L3 := (4 * L2 + 1)%N).
  assert (EV : okGS (([pC; pD; pC; pC] ++ rp pA pC r ++ [pB]) ++ [pB]) = Some (4 * L3 + 1, s1 + 2 * L + 2 * L1 + 3 * L2 + 2 * L3)%N).
  { rewrite <- !app_assoc. cbn [app okGS]. rewrite E1. reflexivity. }
  assert (HU : (N.of_nat (length (shp 1 M ++ [lin3e17_ddj.mkp d 0])) <= s1 + 2 * L + 2 * L1 + 3 * L2 + 2 * L3)%N).
  { rewrite length_app, shp_length. cbn [length].
    pose proof (LpN_ge4 (2 * r + length [pB; pB])) as G4. fold L in G4. cbn [length] in G4.
    replace (2 * r + 2)%nat with (m0 + 2)%nat in G4 by (clear - Em; lia).
    replace (m0 + 5)%nat with (S (S (S (m0 + 2)))) in WS by (clear; lia). rewrite !Nat2N.inj_succ, !N.pow_succ_r' in WS.
    unfold L3, L2, L1. clear - G4 WS LM. lia. }
  assert (NJ : NF (pD :: M ++ yW r)) by (constructor; [reflexivity | apply NF_app; split; assumption]).
  assert (LJ : S (length (M ++ yW r)) = S (S p) + p + 3) by (rewrite length_app, yW_len; clear - LM; lia).
  destruct (spec_gen (S (S p) + p + 3) pD (M ++ yW r) (Z.to_N (cntF (S (S p)) p (G1 Fb) (F2 Fb))) _ _ _ _ NJ LJ Ela Esh EV HU)
    as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  change (plo pD) with 1 in X1, X2, X3, X4, X5, X6, X7. unfold ZfE. rewrite EJ. cbn [tl].
  split; [unfold specE; rewrite EJ; exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [rewrite X4; clear; lia|]. split; [exact X5|]. split.
  - change (Z.of_nat (phi_ pD)) with 0%Z in X6. rewrite <- EJ, ETv in X6.
    replace (2 * p + 6)%nat with (S (S (S p) + p + 3)) by (clear; lia). clear - X6. lia.
  - change (N.of_nat (phi_ pD)) with 0%N in X7. clear - X7. lia.
Qed.
End EvenSpec.
