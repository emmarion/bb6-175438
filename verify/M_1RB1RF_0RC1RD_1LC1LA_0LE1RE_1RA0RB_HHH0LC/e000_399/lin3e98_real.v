From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d16_epk lin3s7_blk lin3e15_psi lin3e23_seq lin3e65_const lin3e65_lock lin3e69_easy lin3e69_seq lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e55_chk lin3e69_stop lin3e76_num lin3e76_stop lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e9_unit lin3e50_sweep lin3e77_real lin3e95_odd lin3e95_even lin3e95_end lin3e95_wake lin3e50_vmap lin3e51_vseg lin3e51_wakef lin3r20_round lin3e9_inv lin3e17_any lin3e98_frz0 lin3e98_wake.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fz_cells p : (2 <= Lp p)%nat -> N.of_nat (lin3b1_jump.rl (Tp :: T1 :: fzr p)) = (11 + 6 * N.of_nat p + kapG 2 p)%N.
Proof.
  intro H2. rewrite fzr_eq.
  pose proof (cells_fam (FO p t1) (2 * LpN p - 1)%N (or_intror eq_refl)) as CF. rewrite cellsO in CF.
  cbn [maxSN baseF hdF rrF levF isOdd tlen] in CF. pose proof (LpN_eq p) as EL.
  specialize (CF ltac:(lia)).
  assert (X1 : ((2 * LpN p - 1 =? 0) = false)%N) by (apply N.eqb_neq; lia).
  assert (X2 : ((2 * LpN p - 1 <=? LpN p) = false)%N) by (apply N.leb_gt; lia).
  rewrite X1, X2 in CF.
  replace (N.to_nat (2 * LpN p - 1)) with (2 * Lp p - 1)%nat in CF by lia.
  unfold kapG, gB in *. replace (LpN p - 2)%N with (2 * LpN p - 1 - LpN p - 1)%N by lia. change (tlen t1) with 1%nat in CF. lia.
Qed.
Theorem Nfz_real ka : (3 <= ka)%nat -> N.of_nat (Nfz (P0K ka)) = bneed (P0K ka).
Proof.
  intro Hk. set (P0 := P0K ka).
  assert (EP : N.of_nat P0 = (23 * LpN (ka - 1) + 4)%N) by (unfold P0, P0K, lK; lia).
  pose proof (lin3e35_kap.kapB_fam (ka - 1) 2 P0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as KB.
  rewrite (lin3e35_kap.tail1 (ka - 1) ltac:(lia)) in KB.
  pose proof (lin3d16_epk.Lp_ge4 (ka - 1)) as L4. pose proof (LpN_eq (ka - 1)) as EL1.
  assert (HP1 : (1 <= P0)%nat) by lia.
  assert (H2 : (2 <= Lp P0)%nat).
  { pose proof (LpN_16 P0 ltac:(lia)) as H16. pose proof (LpN_eq P0). lia. }
  pose proof (fz_cells P0 H2) as FC. pose proof (frz_room0 P0) as FR.
  unfold bneed. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_eq P0) as EL.
  assert (KA : (N.of_nat (ka - 1) <= LpN (ka - 1))%N) by lia.
  lia.
Qed.
Lemma pol_le p : (3 <= p)%nat -> 64 * (Z.of_nat p * Z.of_nat p) + 500 * Z.of_nat p + 1000 <= 4 ^ Z.of_nat (2 * p).
Proof.
  induction p as [|p IH]; [lia|]. intro H3. destruct (Nat.eq_dec p 2) as [->|Hn]; [cbn; lia|].
  specialize (IH ltac:(lia)).
  replace (Z.of_nat (2 * S p)) with (Z.of_nat (2 * p) + 2) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 2) with 16.
  rewrite Nat2Z.inj_succ. set (x := Z.of_nat p) in *. set (xx := x * x) in *.
  replace (Z.succ x * Z.succ x) with (xx + 2 * x + 1) by (unfold xx; ring).
  assert (0 <= x) by (unfold x; lia). assert (0 <= xx) by (unfold xx; nia). lia.
Qed.
Lemma mf0_q p : mf0 (2 * p + 5) = (16 * (p * p) + 84 * p + 110)%nat.
Proof. unfold mf0. ring. Qed.
Lemma pw_split p : 4 ^ Z.of_nat (2 * p + 5) = 1024 * 4 ^ Z.of_nat (2 * p) /\ 4 ^ Z.of_nat (2 * p + 6) = 4096 * 4 ^ Z.of_nat (2 * p) /\
  4 ^ Z.of_nat (2 * p + 4) = 256 * 4 ^ Z.of_nat (2 * p) /\ 4 ^ Z.of_nat (2 * p + 3) = 64 * 4 ^ Z.of_nat (2 * p) /\
  4 ^ Z.of_nat (2 * p) = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p.
Proof.
  repeat split.
  - replace (Z.of_nat (2 * p + 5)) with (Z.of_nat (2 * p) + 5) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 5) with 1024. ring.
  - replace (Z.of_nat (2 * p + 6)) with (Z.of_nat (2 * p) + 6) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 6) with 4096. ring.
  - replace (Z.of_nat (2 * p + 4)) with (Z.of_nat (2 * p) + 4) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 4) with 256. ring.
  - replace (Z.of_nat (2 * p + 3)) with (Z.of_nat (2 * p) + 3) by lia. rewrite Z.pow_add_r by lia. change (4 ^ 3) with 64. ring.
  - replace (Z.of_nat (2 * p)) with (Z.of_nat p + Z.of_nat p) by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Theorem wake_sized p hb w n G g2 : (3 <= p)%nat -> okG w -> (1 <= idx w)%N -> length w = (2 * p + 5)%nat -> (G mod 4 = 0)%N ->
  let E := Ew w - Z.of_N G in let h := hdd hb in
  0 <= E -> 2 * E + 578 * 4 ^ Z.of_nat (2 * p) <= 8192 * (1 + Z.of_nat h) * 4 ^ Z.of_nat (2 * p) ->
  (N.of_nat (Nfz (2 * p + 3)) + 12 * N.of_nat (4 * p + 11) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (4 * p + 11)%nat /\
    Ew Z + Z.of_N ck = 16 * absIseg 0 (2 * p + 3) (Iwk h (2 * p + 5) (2 * p + 3) E) + 16 /\
    (ck <= 12 * N.of_nat (4 * p + 11))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (4 * p + 11) t1, idx Z, n') =
      VS 0 false (4 * p + 11) 0 (16 * absIseg 0 (2 * p + 3) (Iwk h (2 * p + 5) (2 * p + 3) E) + 16 - Z.of_N ck) (n' + lin3s7_blk.cellsW Z) /\
    forall l rr, rden (FO (2 * p + 5) tE, stOf (2 * p + 5) hb (idx w), n) l ([S0]^^(N.to_nat G) *> fzB (2 * p + 3) ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (4 * p + 11) t1, idx Z, n') l ([S0]^^(N.to_nat (g2 - N.of_nat (Nfz (2 * p + 3)) - ck)) *> rr).
Proof.
  intros Hp Hok H1 HL HG E h HE HS Hg.
  pose proof (wake_rden (2 * p + 5) hb w n G (2 * p + 3) g2 Hok H1 HL ltac:(lia) HG) as WR. cbv zeta in WR. fold E h in WR.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). pose proof (pol_le p Hp) as PL.
  set (Q := 4 ^ Z.of_nat (2 * p)) in *. set (x := Z.of_nat p) in *. set (xx := x * x) in *.
  assert (Hx : 3 <= x) by (unfold x; lia). assert (Hh : 0 <= Z.of_nat h <= 1) by (unfold h; destruct hb; cbn; lia).
  assert (HhQ : 0 <= Z.of_nat h * Q) by (apply Z.mul_nonneg_nonneg; lia).
  assert (EM : Z.of_nat (mf0 (2 * p + 5)) = 16 * xx + 84 * x + 110).
  { rewrite mf0_q. unfold xx, x. lia. }
  replace (2 * p + 5 + (2 * p + 3) + 3)%nat with (4 * p + 11)%nat in WR by lia.
  assert (EA : wakeV h (2 * p + 5) (2 * p + 3) E = 16 * absIseg 0 (2 * p + 3) (Iwk h (2 * p + 5) (2 * p + 3) E) + 16).
  { unfold wakeV. rewrite absIseg_eq, dtsN_dseg. reflexivity. }
  rewrite EA in WR. apply WR; clear WR.
  - exact HE.
  - rewrite EM, Q5. replace (8 * (1024 * Q) * (Z.of_nat h + 1)) with (8192 * Q + 8192 * (Z.of_nat h * Q)) by ring.
    replace (8192 * (1 + Z.of_nat h) * Q) with (8192 * Q + 8192 * (Z.of_nat h * Q)) in HS by ring. lia.
  - apply Nat2Z.inj_le. rewrite (Nat2Z.inj_mul 6), six_Lp.
    replace (Z.of_nat (S (2 * p + 3))) with (Z.of_nat (2 * p + 4)) by lia. rewrite Q4.
    rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, Nat2Z.inj_add, EM. fold x. lia.
  - unfold Iwk. replace (Z.of_nat (S (2 * p + 3))) with (Z.of_nat (2 * p + 4)) by lia. rewrite Q5, Q4, Q3.
    replace (8 * (1 + Z.of_nat h) * (1024 * Q)) with (8192 * Q + 8192 * (Z.of_nat h * Q)) by ring.
    replace (8192 * (1 + Z.of_nat h) * Q) with (8192 * Q + 8192 * (Z.of_nat h * Q)) in HS by ring. lia.
  - lia.
Qed.
Lemma mod4_of (G : N) m : Z.of_N G = 4 * m -> (G mod 4 = 0)%N.
Proof. intro H. apply N2Z.inj. rewrite N2Z.inj_mod, H, Z.mul_comm, Z.mod_mul by lia. reflexivity. Qed.
Lemma GK_mod4 m0 l j : (1 <= m0)%nat -> NumL l -> LockedL m0 l -> exists m, Z.of_N (GK (m0 + 2) j) = 4 * m.
Proof.
  intros Hm HN HL. pose proof (GK_val m0 l Hm HN HL j) as E.
  set (X := 4 ^ Z.of_nat (lp l) * ((1440 * aL m0 + 828) * 16 ^ Z.of_nat j)) in *.
  replace ((1440 * aL m0 + 828) * 16 ^ Z.of_nat j) with (4 * ((360 * aL m0 + 207) * 16 ^ Z.of_nat j)) in E by ring.
  set (B := (360 * aL m0 + 207) * 16 ^ Z.of_nat j) in *.
  exists (40 * X + B - 40 * 4 ^ Z.of_nat (lp l) - 505 * aL m0 - 167 - Z.of_N (GK (m0 + 2) j)). lia.
Qed.
Lemma odd_num (P F a aF PF PaF PP Y GKz p : Z) :
  P = 768 * aF + 256 * F -> PP = 768 * PaF + 256 * PF -> 1 <= F -> 5 <= a -> 0 <= aF -> 0 <= PF -> 0 <= PaF -> 4096 * PF <= PP ->
  1000000 <= P -> 1000000 * P <= PP -> a <= P -> p = 46 * a + 12 ->
  15 * Y = 47040 * PP - 167040 * (16 * PF) + 390 * P - 1044 * (16 * F) + 1920 * a + 624 ->
  5 * GKz = 160 * (1440 * PaF + 828 * PF) + (1440 * aF + 828 * F) - 160 * P - 2020 * a - 668 ->
  0 <= 2 * (4096 * PP) - 8 - 2 * Y - (3 * GKz + 18 * p + 52) /\
  2 * (2 * (4096 * PP) - 8 - 2 * Y - (3 * GKz + 18 * p + 52)) + 578 * PP <= 16384 * PP.
Proof. intros. lia. Qed.
Lemma even_num (u Fk a aF uF ua uaF uu Y GKz p : Z) :
  u = 768 * aF + 256 * Fk -> uu = 768 * uaF + 256 * uF -> 16384 * uF <= uu -> 50000000 * ua <= uu -> 1000000000 * u <= uu ->
  0 <= uF -> 0 <= ua -> 1000000000 <= u -> 16384 * Fk <= u -> 50000000 * a <= u -> 65536 <= Fk -> 21 <= a -> 0 <= aF -> p = 46 * a + 12 ->
  15 * Y = 61440 * uu - 171048960 * uF - 1382400 * ua - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  5 * GKz = 160 * (92160 * uaF + 52992 * uF) + (23040 * aF + 13248 * Fk) - 160 * (4 * u) - 2020 * a - 668 ->
  0 <= 4096 * (16 * uu) - 8 - 2 * Y - (3 * GKz + 18 * p + 52) /\
  2 * (4096 * (16 * uu) - 8 - 2 * Y - (3 * GKz + 18 * p + 52)) + 578 * (16 * uu) <= 8192 * (16 * uu).
Proof. intros. lia. Qed.
Lemma Iwk_Iw h p Ev Y GKz Gz : Gz = 3 * GKz + 18 * Z.of_nat p + 52 ->
  Ev = (1 + Z.of_nat h) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y ->
  Iwk h (2 * p + 5) (2 * p + 3) (Ev - Gz) = 4 * Y + 6 * GKz + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4).
Proof.
  intros EG EE. unfold Iwk. destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ).
  replace (Z.of_nat (S (2 * p + 3))) with (Z.of_nat (2 * p + 4)) by lia. rewrite EE, EG, Q5, Q6, Q4.
  set (Q := 4 ^ Z.of_nat (2 * p)). set (hh := Z.of_nat h).
  replace (8 * (1 + hh) * (1024 * Q)) with (8192 * Q + 8192 * (hh * Q)) by ring.
  replace ((1 + hh) * (4096 * Q)) with (4096 * Q + 4096 * (hh * Q)) by ring. lia.
Qed.
Theorem wake_odd_law m0 l Fb0 n g2 : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2) - 1)%nat in
  let Gs := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)) in
  let Fbs := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YsZ p (KfL p) Gs Fbs) (GK (m0 + 2) (kOf l - 1))) + 16 in
  (bneed P0 + 12 * N.of_nat (4 * p + 11) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (4 * p + 11)%nat /\ Ew Z + Z.of_N ck = V /\
    (ck <= 12 * N.of_nat (4 * p + 11))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (4 * p + 11) t1, idx Z, n') = VS 0 false (4 * p + 11) 0 (V - Z.of_N ck) (n' + lin3s7_blk.cellsW Z) /\
    forall L rr, rden (FO (2 * p + 5) tE, stOf (2 * p + 5) false (idx (ZfO m0 l Fb0)), n) L
                      ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (4 * p + 11) t1, idx Z, n') L ([S0]^^(N.to_nat (g2 - bneed P0 - ck)) *> rr).
Proof.
  intros Hm Ho HR p P0 nn Gs Fbs V Hg. subst Gs Fbs. pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  pose proof (gap_odd m0 l Hm Ho HR) as EG. fold nn p in EG.
  pose proof (P0K_real m0 l Hm HN HL) as EP. fold P0 p in EP.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. fold P0 in ENf. clearbody P0. subst P0.
  destruct (atomsO m0 l Hm Ho HN HL) as (A1 & A2 & A3 & A4 & A5 & A6).
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2. pose proof (lev_pa m0 l Hm HN HL) as Pa. fold p in Pa.
  pose proof (P4_big m0 l Hm HN HL) as PB.
  pose proof (Yodd_val m0 l Hm Ho HR Fb0) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm HN HL (kOf l - 1)) as GV.
  destruct (GK_mod4 m0 l (kOf l - 1) Hm HN HL) as [mg EMg].
  assert (EK : 16 ^ Z.of_nat (kOf l) = 16 * 16 ^ Z.of_nat (kOf l - 1)).
  { replace (Z.of_nat (kOf l)) with (Z.of_nat (kOf l - 1) + 1) by lia. rewrite Z.pow_add_r by lia. change (16 ^ 1) with 16. ring. }
  rewrite EK in *. fold p in A1, A3, A5, PB, Y15, GV.
  set (Y := YsZ p (KfL p) _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (kOf l - 1))) in *.
  set (F := 16 ^ Z.of_nat (kOf l - 1)) in *. set (P := 4 ^ Z.of_nat p) in *. set (a := aL m0) in *.
  set (G := gapEnd (m0 + 2) nn 4) in *.
  assert (EGz : Z.of_N G = 3 * GKz + 18 * Z.of_nat p + 52) by (rewrite EG; unfold GKz; lia).
  assert (F1 : 1 <= F) by (unfold F; apply (Z.pow_le_mono_r 16 0); lia).
  assert (PF0 : 0 <= P * F) by (apply Z.mul_nonneg_nonneg; lia).
  assert (aF0 : 0 <= a * F) by (apply Z.mul_nonneg_nonneg; lia).
  assert (PaF0 : 0 <= P * (a * F)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HP : P = 768 * (a * F) + 256 * F) by lia.
  assert (HPP : P * P = 768 * (P * (a * F)) + 256 * (P * F)).
  { transitivity (P * (768 * (a * F) + 256 * F)); [f_equal; exact HP | ring]. }
  assert (HPF : 4096 * (P * F) <= P * P).
  { replace (4096 * (P * F)) with (P * (4096 * F)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (HPb : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; lia).
  destruct (odd_num P F a (a * F) (P * F) (P * (a * F)) (P * P) Y GKz (Z.of_nat p) HP HPP F1 A4 aF0 PF0 PaF0 HPF PB HPb A5 Pa
              ltac:(lia) ltac:(lia)) as [N1 N2].
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). fold P in QQ.
  assert (EvZ : Ew (ZfO m0 l Fb0) = (1 + Z.of_nat (hdd false)) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y).
  { rewrite <- Ew_Ev, HEv. change (Z.of_nat (hdd false)) with 1. lia. }
  pose proof (wake_sized p false (ZfO m0 l Fb0) n G g2 ltac:((clear - A6 EK F HP HPF HPb K2 P PB Pa a p; lia)) Hok H1 HLn (mod4_of G (3 * mg + 207 * a + 67) ltac:((clear - A6 EG EK EMg F G GKz HP HPF HPb K2 P PB Pa a p; lia)))) as WS.
  cbv zeta in WS. rewrite (Iwk_Iw (hdd false) p _ Y GKz _ EGz EvZ) in WS.
  change (Z.of_nat (hdd false)) with 1 in *. rewrite Q6, QQ in EvZ. rewrite QQ in WS.
  specialize (WS ltac:((clear - A4 A5 EG EMg EvZ F G GKz GV HP HPb K2 P PB PF0 Pa Y Y15 a p; lia)) ltac:((clear - A3 EG EMg EvZ F G GKz GV HP HPF HPb K2 P PB Pa Y Y15 a p; lia)) ltac:((clear - A6 EK ENf F HP HPF HPb Hg K2 P PB Pa a p; lia))).
  destruct WS as (Z & n' & ck & B1 & B2 & B3 & B4 & B5 & B6 & B7 & R).
  exists Z, n', ck. unfold V, Iw. fold Y GKz.
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact B6|].
  split; [exact B7|]. rewrite <- ENf. exact R.
Qed.
Theorem wake_even_law m0 l Fb n g2 : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2))%nat in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (m0 + 2) (kOf l))) + 16 in
  (bneed P0 + 12 * N.of_nat (4 * p + 11) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (4 * p + 11)%nat /\ Ew Z + Z.of_N ck = V /\
    (ck <= 12 * N.of_nat (4 * p + 11))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (4 * p + 11) t1, idx Z, n') = VS 0 false (4 * p + 11) 0 (V - Z.of_N ck) (n' + lin3s7_blk.cellsW Z) /\
    forall L rr, rden (FO (2 * p + 5) tE, stOf (2 * p + 5) true (idx (ZfE l Fb)), n) L
                      ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (4 * p + 11) t1, idx Z, n') L ([S0]^^(N.to_nat (g2 - bneed P0 - ck)) *> rr).
Proof.
  intros Hm He HR HF p P0 nn G1 F2 V Hg. subst G1 F2. pose proof HR as (_ & HN & HL & _).
  assert (Hm1 : (1 <= m0)%nat) by lia.
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  pose proof (gap_even m0 l Hm He HR) as EG. fold nn p in EG.
  pose proof (P0K_real m0 l Hm1 HN HL) as EP. fold P0 p in EP.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. fold P0 in ENf. clearbody P0. subst P0.
  destruct (atoms m0 l Hm He HN HL) as (A1 & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & _).
  destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm1 HN HL (kOf l)) as GV.
  destruct (GK_mod4 m0 l (kOf l) Hm1 HN HL) as [mg EMg].
  fold p in A1, A5, A9, B1, B2, B3, B4, B5, B6, B7, B8, B9, GV. rewrite A1, A4 in GV.
  set (Y := YF (S (S p)) p _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (kOf l))) in *.
  set (Fk := 16 ^ Z.of_nat (kOf l - 1)) in *. set (u := 4 ^ Z.of_nat (p - 1)) in *. set (a := aL m0) in *.
  set (G := gapEnd (m0 + 2) nn 4) in *.
  assert (EGz : Z.of_N G = 3 * GKz + 18 * Z.of_nat p + 52) by (rewrite EG; unfold GKz; lia).
  assert (aF0 : 0 <= a * Fk) by (apply Z.mul_nonneg_nonneg; lia).
  destruct (even_num u Fk a (a * Fk) (u * Fk) (u * a) (u * (a * Fk)) (u * u) Y GKz (Z.of_nat p) A5 ltac:((clear - A4 A5 A7 A8 A9 B7 Fk Y Y15 a p u; lia)) B1 B2 B3 B4 B5 B6 B8 B9 A7 A8 aF0 A9
              ltac:((clear - A4 A5 A7 A8 A9 Fk Y Y15 a p u; lia)) ltac:((clear - A4 A5 A7 A8 A9 EMg Fk GKz GV a p u; lia))) as [N1 N2].
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). rewrite A1 in QQ.
  assert (EvZ : Ew (ZfE l Fb) = (1 + Z.of_nat (hdd true)) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y).
  { rewrite <- Ew_Ev, HEv. change (Z.of_nat (hdd true)) with 0. lia. }
  pose proof (wake_sized p true (ZfE l Fb) n G g2 ltac:((clear - A4 A7 A8 A9 Fk a p; lia)) Hok H1 HLn (mod4_of G (3 * mg + 207 * a + 67) ltac:((clear - A4 A5 A7 A8 A9 EG EMg Fk G GKz Y Y15 a p u; lia)))) as WS.
  cbv zeta in WS. rewrite (Iwk_Iw (hdd true) p _ Y GKz _ EGz EvZ) in WS.
  change (Z.of_nat (hdd true)) with 0 in *. rewrite Q6, QQ in EvZ. rewrite QQ in WS.
  specialize (WS ltac:((clear - A1 A4 A5 A7 A8 A9 B2 B6 EG EMg EvZ Fk G GKz GV Y Y15 a p u; lia)) ltac:((clear - A4 A5 A7 A8 A9 B1 B2 B3 B6 B8 B9 EG EMg EvZ Fk G GKz GV Y Y15 a p u; lia)) ltac:((clear - A4 A5 A7 A8 A9 ENf Fk Hg Y Y15 a p u; lia))).
  destruct WS as (Z & n' & ck & B1' & B2' & B3' & B4' & B5' & B6' & B7' & R).
  exists Z, n', ck. unfold V, Iw. fold Y GKz.
  split; [exact B1'|]. split; [exact B2'|]. split; [exact B3'|]. split; [exact B4'|]. split; [exact B5'|]. split; [exact B6'|].
  split; [exact B7'|]. rewrite <- ENf. exact R.
Qed.
