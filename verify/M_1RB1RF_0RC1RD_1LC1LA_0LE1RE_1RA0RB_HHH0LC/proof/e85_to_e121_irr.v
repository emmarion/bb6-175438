(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e109_to_e112_eb e15_to_e17_bval e17_to_e54_endl
 e22_to_e57_ev e25_to_e67_next e51_to_z07_low e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e74_to_e76_ev e74_to_e91_irr e74_to_e96_ind.
From L3 Require lin3e35_kap lin3e76_gap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e121_irr.
Import lin3r_rules lin3d24_leftend lin3d25_train lin3e17_val lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e23_end
 lin3e29_chain lin3e35_kap lin3e48_abse lin3e50_btrain lin3e51_wakef lin3e56_memo lin3e60_c0 lin3e65_const lin3e65_lock lin3e69_easy lin3e69_seq
 lin3e71_step lin3e72_ind lin3e72_join lin3e74_ctr lin3e74_c0 lin3e74_cyc lin3e74_run lin3e75_all lin3e76_gap lin3e79_room lin3e91_irr lin3e121_c0.
Section IrrL.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp l) (KfL (lp l)) (m0 + 2))).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation Fb1 := (Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)).
Lemma c0_price_max : EvEK p x0 <= 274 * Q.
Proof using Hm HR HNA2.
  pose proof (EV0_15 m0 l Hm HR HNA2). destruct (a_small m0 l Hm HR HNA2).
  assert (0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia). lia.
Qed.
Lemma irr_size Fb q : Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x0 - Z.of_N (Fb - 4).
Proof using Hm HR HNA2.
  intro HI. change (EvEOf p x0) with (EvEK p x0).
  pose proof c0_price_max. pose proof (Q_big m0 l Hm HNl HLl). pose proof (lin3e112_eb.pow4_lin p).
  assert (Hq : (q < 2 * p + 5)%nat).
  { destruct (Nat.lt_ge_cases q (2 * p + 5)) as [Hq|Hq]; [exact Hq|].
    assert (H2 : 4 ^ Z.of_nat (2 * p + 5) <= 4 ^ Z.of_nat q) by (apply Z.pow_le_mono_r; lia).
    replace (Z.of_nat (2 * p + 5)) with (2 * Z.of_nat p + 5) in H2 by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r in H2 by lia. change (4 ^ 5) with 1024 in H2. change (4 ^ 2) with 16 in H2. lia. }
  lia.
Qed.
(* The excess over a regular entrance pays for the final death sweep. *)
Lemma irr_excess Fb hs : Fb1I m0 l Fb hs - Fb1 =
  16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) hs + Z.of_N Fb + Z.of_N (sumN hs) +
  2 * Z.of_nat (length hs) + 17 - EvEK p x0.
Proof using Hm HR HNA2.
  rewrite (Fb1_val m0 l Hm HR HNA2). unfold Fb1I, visitFb, visitV.
  change (visitX m0 0) with x0. rewrite (x0_val m0 l Hm HR HNA2), (lev_pa m0 l Hm HNl HLl). lia.
Qed.
Lemma irrL_room Fb hs : 80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) hs ->
  let B := Fb1I m0 l Fb hs in
  Fb1 <= B /\ Good m0 l 0 (Z.to_N B) /\
  exists G : nat, Z.to_nat (gapZ p c K kap gA gB (Z.to_N B) 0) = (4 + G)%nat /\
    lin3d27_death.Kd (P0K kap) <= Z.of_nat G - lin3d25_comp.Uout (P0K kap) /\
    Z.of_nat G - lin3d25_comp.Uout (P0K kap) - lin3d27_death.Kd (P0K kap) = gDeath m0 l Fb hs.
Proof using Hm HR HNA2.
  intros HA B. pose proof (irr_excess Fb hs) as Delta. fold B in Delta. pose proof c0_price_max as Max.
  assert (D : 1000 * Q <= B - visitFb m0 l 0) by (rewrite <- (Fb1_val m0 l Hm HR HNA2); lia).
  split; [lia|]. destruct (visit_ready m0 l Hm HNl HLl 0 B ltac:(lia) ltac:(lia)) as [H E].
  split; [exact H|]. destruct H as [H4 _].
  pose proof (KdU_bnd (P0K kap) ltac:(unfold P0K; lia)) as KU.
  pose proof (lin3e17_law.LpN_Z (P0K kap)) as ELP.
  replace (Z.of_nat (S (P0K kap))) with (4 + 2 * Z.of_nat p) in ELP by (rewrite (P0K_real m0 l Hm HNl HLl); lia).
  rewrite Z.pow_add_r, Z.pow_mul_r in ELP by lia. change (4 ^ 4) with 256 in ELP. change (4 ^ 2) with 16 in ELP.
  unfold gapZ, gDeath. fold B. cbn [FbQ].
  exists (Z.to_nat (gK p K (xqN kap 0) (Z.to_N B)) - 4)%nat.
  rewrite (gK_val m0 l Hm HNl HLl), Z2N.id in * by lia. lia.
Qed.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Theorem irrL_run Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  Fb1 <= Fb1I m0 l Fb (dtsN q) ->
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (Fb1I m0 l Fb (dtsN q)))
     (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod HI Hcost HF HB.
  destruct (c0_prem m0 l Hm HR HNA2) as (Hx & HG6 & ET).
  unfold winsB in HW. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [W0 _].
  destruct (c0_law p (m0 + 5) jw0 x0 G0 Fb q g W0 Hx HG6 HF4 ET Hmod (irr_size Fb q HI) Hcost 0inf (KAc ++ KA) rr) as [_ W].
  apply (start_extra m0 l Hm HR HNA2); [exact HSB|exact HB|apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF|].
  replace (n0Z p K kap + 1 + Fb1I m0 l Fb (dtsN q) - Fb1) with (c0n0 p q x0 G0 Fb); [exact W|].
  destruct HNl as (Hp & _). destruct (kOK_ok p K (kOK_KfL p Hp)) as (_ & Ea & _).
  pose proof (irr_excess Fb (dtsN q)) as Delta. rewrite dtsN_length in Delta.
  unfold c0n0, n0Z. change (EvEOf p x0) with (EvEK p x0). rewrite Ea. lia.
Qed.
End IrrL.
Import lin3e96_ind lin3e78_real.
Section SeqL.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation kap := (S n + 2)%nat.
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))).
Local Notation x0 := (lin3e23_end.x0N (S n + 2)).
Theorem irrL_seq Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat p <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  exists gd : nat, Z.of_nat gd = gDeath (S n) l Fb (dtsN q) /\
  lin3e23_end.Start p (map N.to_nat (lTkA l)) G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  DthAt n true gd
    (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof.
  intros HF4 Hmod Hq HI Hcost HF. pose proof (memo_seq_closed n) as HR.
  destruct (irrL_room (S n) l ltac:(lia) HR (na_seq n) Fb (dtsN q)
    (absI_big (S n) l ltac:(lia) HR Fb q Hq HI)) as (HB & HG & G & EG & Hroom & Eg).
  pose proof (irrL_run (S n) l ltac:(lia) HR (na_seq n) (gsb_seq n) (jwN n) _ (wins_all n)
    Fb q g rr HF4 Hmod HI Hcost HF HB) as R1.
  set (R := fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)) in *.
  assert (HFz : lin3e25_body.Fin R) by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  destruct (at_death n true _ R R G HFz HG ltac:(unfold first_gap; rewrite EG, lin3b1_jump.zeros_add; reflexivity) Hroom)
    as (gd & Egd & R2).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ R1 R2).
Qed.
End SeqL.
End lin3e121_irr.
