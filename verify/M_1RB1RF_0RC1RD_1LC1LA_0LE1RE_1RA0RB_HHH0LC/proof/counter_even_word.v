(* In numbers: the last visit and the stop of a level at both parities, and the round that changes the sizes on an even early level. *)
From Coq Require Import ZArith Lia.
From L3 Require counter_stop fall_early fall_early_value register_climb register_late register_round size_costs size_level word_block.
From L3 Require Import counter_level counter_pass counter_visit register_size.
Import counter_visit register_climb counter_stop counter_cycle counter_level register_late counter_level_numbers size_level size_costs counter_pass
 counter_pass_even fall_early_value counter_level_stop counter_level_sizes.
Local Open Scope Z_scope.
Section Defs.
Variables (m0 : nat).
Local Notation b := (Nat.even m0).
(* THE LAST VISIT. The register before the stop is a visit of the counter: visit k at an odd level, visit k + 1 at an even one, where it has
   a letter more and a marker less. At both it has the letters of the stop and one marker less, and the price of the stop is the next one.
   All numbers of the stop come from the price lastY of this visit. *)
Definition lastJ : nat := if b then S (kOf m0) else kOf m0.
Definition lastY : Z := visitY m0 lastJ.
Definition lastQ : nat := if b then (lp m0 - 1)%nat else lp m0.
Definition lastP : Z := if b then 16 * lastY + 94 * p4 (lp m0) else visitP m0 lastJ.
Definition lastV : Z := fall_early.exitV lastQ (stopM b m0) lastP.
Definition lastA : Z := exitRow lastQ (stopM b m0) lastP.
End Defs.
Section Stop.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation b := (Nat.even m0).
Local Notation P := (p4 (lp m0)).
Local Notation K := (levK m0).
Local Notation y := (lastY m0).
Local Notation V := (fall_early.exitV (stopQ b m0) (stopM b m0) (stopP b m0)).
Lemma last_num : S (lastQ m0) = stopQ b m0 /\ (if b then 4 else 1) * p4 (lastQ m0) = P /\ p4 (stopM b m0) = (if b then 16 else 4) * P.
Proof using Type. clear Hm.
  pose proof (lp_pos m0) as Hp. unfold lastQ. destruct b; cbn [stopM stopQ].
  - split; [lia|]. rewrite !fourS, <- (p4_pred (lp m0)) by lia. split; [reflexivity|lia].
  - rewrite fourS. repeat split; lia.
Qed.
(* The price in the powers of the level. At an even level it is four times as large. *)
Lemma last_size : (if b then 60 * y = 120 * P + 87 * K + 960 * a + 312 else 240 * y = 120 * P + 87 * K + 3840 * a + 1248) /\
  45 * a <= K /\ (if b then 64 else 16) * K <= P /\ 5 <= a /\ 768 * a <= P /\ 1000000 <= P.
Proof using Hm.
  destruct (base_room m0 Hm) as [R A5]. pose proof (P4_L m0). pose proof (P4_big m0). destruct (levK_le m0 Hm) as [_ KP]. pose proof (kOf_par m0) as Kp. pose proof (lev_pa m0) as Pa.
  pose proof (lev_am m0) as Am. pose proof (pow4_lin (p - m0 - 1)) as Lin. fold K in Lin.
  pose proof (visitY_15 m0 (lastJ m0)) as Y. fold (lastY m0) in Y. pose proof (growth_size m0 (lastJ m0) (if b then 1 else 2) ltac:(unfold lastJ; destruct b; lia)) as G.
  destruct b; [change (p4 1) with 4 in G|change (p4 2) with 16 in G]; lia.
Qed.
Lemma last_price : lastP m0 = if b then 16 * y + 94 * P else 4 * y + 24 * P.
Proof using Type. clear Hm. pose proof (P4_L m0). unfold lastP, visitP. fold (lastY m0). destruct b; lia. Qed.
(* The value is the one of visit lastJ at both parities. *)
Lemma last_value : lastV m0 = visitV m0 (lastJ m0) /\ 15 * lastV m0 = 4096 * (P * P) - 1920 * (P * y) - 76.
Proof using Type. clear Hm.
  pose proof (visit_price m0 (lastJ m0)) as V0. fold (lastY m0) in V0.
  assert (E : 15 * lastV m0 = 4096 * (P * P) - 1920 * (P * y) - 76); [|lia]. destruct last_num as (_ & EQ & _). pose proof (stop_width b m0) as Wd.
  unfold lastV. rewrite fall_early.exitV_15. replace (S (stopM b m0 + lastQ m0)) with (2 * p + 2)%nat by (unfold lastQ in *; pose proof (lp_pos m0); destruct b; cbn [stopQ] in Wd; lia).
  rewrite double_power. change (p4 2) with 16. rewrite last_price, <- EQ. destruct b; ring.
Qed.
Lemma last_row : 3 * (lastA m0 - lastV m0) = (if b then 104 * P - 48 * y else 32 * P - 12 * y) + 22.
Proof using Type. clear Hm.
  destruct last_num as (_ & EQ & EM). pose proof (register_size.LpN_Z (stopM b m0)) as LM. pose proof (register_size.LpN_Z (lastQ m0)) as LQ.
  rewrite fourS in LM, LQ. unfold lastA, exitRow. fold (lastV m0). rewrite last_price. unfold LN_. destruct b; lia.
Qed.
Lemma last_count : P <= lastA m0 - lastV m0 <= 38 * P /\ lastV m0 mod 4 = 0 /\ lastA m0 mod 4 = 2.
Proof using Hm.
  destruct last_size as (EA & W1 & WP & A5 & AP & P6). pose proof last_row as R. pose proof (exitV_4 (lastQ m0) (stopM b m0) (lastP m0)) as V4. fold (lastV m0) in V4.
  pose proof (p4_pred p (lp_pos m0)) as P4. destruct b; lia.
Qed.
(* The value in the square of 4 ^ p. *)
Lemma last_range : (if b then 1 else 170) * (P * P) <= lastV m0 <= (if b then 18 else 210) * (P * P) /\ 1000000 * P <= P * P.
Proof using Hm.
  destruct last_size as (EA & W1 & WP & A5 & AP & P6). destruct last_value as [_ VP].
  assert (P * ((if b then 20 else 5) * P) <= P * (10 * y) <= P * ((if b then 21 else 6) * P)) by (split; (apply Z.mul_le_mono_nonneg_l; [lia|destruct b; lia])).
  pose proof (Z.mul_le_mono_nonneg_r _ _ P ltac:(lia) P6). destruct b; lia.
Qed.
(* The numbers of a level in the letters p - 1. *)
Lemma sizes : LN_ p = 4 * LN_ (p - 1) + 1 /\ LN_ (S (S p)) = 64 * LN_ (p - 1) + 21 /\ Z.of_nat p = 46 * a + 12 /\ 60 * Z.of_nat p <= LN_ (p - 1) /\ P = 3 * LN_ (p - 1) + 1.
Proof using Hm.
  pose proof (lev_pa m0) as Pa. destruct (base_room m0 Hm) as [_ A5]. pose proof (P4_L m0) as L4. pose proof (LpN_lin (p - 3)) as Li.
  assert (E1 : LN_ p = 4 * LN_ (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; apply LN_S).
  assert (60 * Z.of_nat p <= LN_ (p - 1)) by (unfold LN_; replace (p - 1)%nat with (S (S (p - 3))) by lia; rewrite !word_block.LpN_S; lia).
  rewrite !LN_S, E1. repeat split; lia.
Qed.
(* THE ROUND THAT CHANGES THE SIZES, in numbers. *)
Lemma shift_num : 6 * LN_ (p - 1) = 2 * P - 2 /\ 6 * LN_ p = 8 * P - 2 /\ 6 * LN_ (S (S p)) = 128 * P - 2 /\
  shiftY p y = 4 * y - 8 * P /\ shiftB p (landY m0) y = 34 * P - 16 * y + 80 * a + 26 /\ shiftA (S p) p (landY m0) y = 64 * y - 8 * P - 240 * a - 78.
Proof using Hm.
  destruct sizes as (L0 & L2 & _ & _ & P4). unfold shiftA, shiftB, shiftY. rewrite L2, L0. unfold landY. lia.
Qed.
Lemma stop_next : stopP b m0 = nextP (stopM b m0) (landY m0) (lastP m0).
Proof using Hm.
  destruct last_num as (_ & _ & EM). destruct shift_num as (_ & _ & _ & _ & _ & SA). pose proof (visitY_S m0 (kOf m0)) as X1.
  unfold nextP. rewrite EM, last_price. unfold stopP, lastY, lastJ, landY in *. destruct b; cbv zeta; lia.
Qed.
(* THE LAST MARKER. From the last visit to the stop the train has one marker more. *)
Theorem last_turn : V = 16 * lastV m0 + 384 * (p4 (lastQ m0) * (landY m0 - 2)) + 76 /\
  stopA b m0 - V = 4 * (lastA m0 - lastV m0) + 3 * landY m0 - 28.
Proof using Hm. destruct last_num as (EQ & _). unfold stopA. rewrite stop_next, <- EQ. apply one_more. Qed.
(* Like every visit it crosses its train. At an even level its price is four times that of the visits before, and a multiple of the size. *)
Lemma last_crosses : counter_fall.crosses (lastQ m0) (stopM b m0) (lastP m0).
Proof using Hm.
  pose proof (visit_crosses m0 Hm (kOf m0) (le_n _)) as Odd. destruct last_num as (_ & EQ & _). destruct last_size as (Y & E0 & E1 & A5 & _).
  destruct sizes as (_ & _ & Pa & La & P4). pose proof (size_costs.room_bounds (S (S p))) as [U _]. destruct shift_num as (_ & _ & L2 & _).
  unfold lastQ, lastP, lastJ in *. destruct b; cbn [stopM] in *; [|exact Odd].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [|lia].
  replace (16 * y + 94 * P) with (2 * (8 * y + 47 * P)) by ring. rewrite Z.even_mul. reflexivity.
Qed.
(* The two markers in front of the first register of an even level. The second one only has to leave a gap in front of the new register. *)
Hypothesis He : b = true.
Lemma two_ok H : 4 * shiftY p y + 6 * LN_ (S (S p)) - Z.of_nat H <= AP (S (S p)) + 2 -> takesTwo (S p) y (6 * register_round.Lp p) H.
Proof using Hm He.
  intro R. destruct sizes as (_ & _ & Pa & La & P4). destruct last_size as (Y & E0 & E1 & A5 & _). rewrite He in Y, E1. destruct shift_num as (_ & L0 & _ & SY & _).
  pose proof (size_costs.room_bounds (S p)) as [U _]. assert (L1 : LN_ (S p) = 4 * LN_ p + 1) by apply LN_S. pose proof (Lp6_Z p) as EL.
  pose proof (p4_pred p ltac:(lia)) as P2.
  assert (EA : y = 2 * (8 * visitY m0 (kOf m0) - 120 * a - 39)) by (unfold lastY, lastJ; rewrite He, visitY_S; ring). unfold takesTwo. cbv zeta. rewrite EL. fold (shiftY p y). rewrite SY.
  split; [rewrite EA, Z.even_mul; reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [replace (4 * y - 8 * P) with (2 * (2 * y - 4 * P)) by ring; rewrite Z.even_mul; reflexivity|]. rewrite <- SY. exact R.
Qed.
Theorem shift_ok : shiftOK (S p) p (landY m0) y.
Proof using Hm He.
  destruct sizes as (_ & _ & Pa & La & P4). destruct last_size as (Y & E0 & E1 & A5 & _). rewrite He in Y, E1. destruct shift_num as (Lm1 & L0 & L2 & SY & SB & SA).
  pose proof (size_costs.room_bounds (S (S p))) as [U2 _]. pose proof (size_costs.room_bounds (p - 1)) as [U1 _]. pose proof (size_costs.room_bounds p) as [U0 _].
  assert (B0 : (p + 3 <= Z.to_nat (shiftB p (landY m0) y))%nat) by lia.
  split; [apply two_ok; unfold shiftA in SA; unfold one_marker.mark; lia|].
  split; [rewrite SB; replace (34 * P - _ + _ + _) with (2 * (17 * P - 8 * y + 40 * a + 13)) by ring; rewrite Z.even_mul; reflexivity|]. split; lia.
Qed.
End Stop.
