(* The numbers of an early level depend only on the number of the level. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require child_behind_parent register_climb register_jump register_late register_round size_costs size_level word_block word_cell_count
 word_value word_top.
From L3 Require Import counter_pass counter_table size_early register_size.

Module counter_level.
Import counter_cycle register_late register_jump register_climb word_block size_level size_costs register_cost_z.
(* The number of round trips whose price leaves room for the next: those with 2 i + m + 5 <= p. *)
Definition kOf (m : nat) : nat := ((lp m - m - 5) / 2 + 1)%nat.
Local Open Scope Z_scope.
Definition tailO (m : nat) (A : list N) : list N := visK (lp m) A (startY m) (landY m) (kOf m).
Local Open Scope nat_scope.
Export register_cost_z.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Lemma LpN_16 n : (3 <= n)%nat -> (16 * N.of_nat n <= LpN n)%N.
Proof. intro H. destruct n as [|[|n]]; [lia..|]. rewrite !LpN_S. pose proof (size_level.LpN_lin n). lia. Qed.
Lemma lp_pos m : (1 <= lp m)%nat.
Proof. pose proof (lp_pk m). cbn [pk] in *. lia. Qed.
End counter_level.

Module counter_level_numbers.
Import register_climb word_block word_value(Ew, edg) counter_cycle counter_seed counter_level register_late size_level.
Local Open Scope Z_scope.
Lemma double_power p n : p4 (2 * p + n) =
  p4 n * (p4 p * p4 p).
Proof. replace (2 * p + n)%nat with (n + (p + p))%nat by lia. rewrite !p4plus. reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp m0)).
Lemma lev_pa : Z.of_nat p = 46 * a + 12.
Proof. pose proof (lp_pk m0) as E. cbn [pk] in E. unfold aL. lia. Qed.
Lemma lev_a4 : 3 * a + 1 = p4 (S m0).
Proof. pose proof (register_size.Lp_Z m0). unfold aL. lia. Qed.
Lemma lev_L4 : 3 * L + 1 = p4 (S p).
Proof. pose proof (register_size.LpN_Z p). unfold LN_. lia. Qed.
Lemma lev_am : 4 * Z.of_nat m0 + 1 <= a.
Proof. pose proof (register_climb.Lp_ge m0). unfold aL. lia. Qed.
Lemma lev_Lp : 16 * Z.of_nat p <= L.
Proof. pose proof lev_pa. pose proof lev_am. pose proof (LpN_16 p ltac:(lia)). unfold LN_. lia. Qed.
(* THE COUNTER of a level: the price of round trip i is visitY m0 (S i), and visit j has four times visitY m0 j. *)
(* THE SIZE OF A PRICE. Times 4 ^ d, where d is what the index leaves of the size of the level, the moving part is one number for all visits:
   120 * 4 ^ p + 87 * levK. All bounds on the prices of the counter come from this law. *)
Definition levK : Z := p4 (p - m0 - 1).
Lemma levK_P : (3 * a + 1) * levK = p4 p.
Proof. pose proof lev_pa. pose proof lev_am. unfold levK. rewrite lev_a4, <- p4plus. f_equal. lia. Qed.
Lemma growth_size i d : (2 * i + m0 + 1 + d = p)%nat -> p4 d * growth m0 i = 120 * p4 p + 87 * levK.
Proof.
  intro E. rewrite <- levK_P. unfold levK, growth. replace (p - m0 - 1)%nat with (d + 2 * i)%nat by lia.
  rewrite p4plus, (p4_eq (2 * i)), Nat2Z.inj_mul, Z.pow_mul_r by lia. change (4 ^ Z.of_nat 2) with 16. ring.
Qed.
Lemma growth_fit i d : (2 * i + m0 + 1 + d <= p)%nat -> p4 d * growth m0 i <= 120 * p4 p + 87 * levK.
Proof.
  intro E. assert (G : 0 <= growth m0 i) by (unfold growth; pose proof lev_am; apply Z.mul_nonneg_nonneg; lia).
  rewrite <- (growth_size i (p - 2 * i - m0 - 1)) by lia. apply Z.mul_le_mono_nonneg_r; [exact G|apply compare_p4; lia].
Qed.
Lemma lev_trip i : (2 * i + m0 + 5 <= p)%nat -> tripOK p (startY m0) (landY m0) i.
Proof.
  intro Hi. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_Lp as Lp16. rewrite fourS in L4.
  assert (L1 : LN_ (S p) = 4 * L + 1) by (unfold LN_; rewrite LpN_S; lia).
  pose proof (size_costs.room_bounds p) as [U0 _]. pose proof (size_costs.room_bounds (S p)) as [U1 _].
  pose proof (growth_fit i 4 ltac:(lia)) as PB. change (p4 4) with 256 in PB. pose proof levK_P as KP.
  assert (K4 : 4 * levK <= p4 p) by (rewrite <- KP; apply Z.mul_le_mono_nonneg_r; [apply Z.lt_le_incl, four_pos|lia]).
  pose proof (visitY_15 m0 i) as Y0. pose proof (visitY_S m0 i) as Y1. pose proof (visitY_S m0 (S i)) as Y2. pose proof (visitY_pos m0 i) as Y3. unfold startY in Y3.
  unfold tripOK, tripB. change (price _ _) with (visitY m0). unfold landY.
  set (y0 := visitY m0 i) in *. set (y1 := visitY m0 (S i)) in *. set (y2 := visitY m0 (S (S i))) in *.
  assert (Top : 256 * y0 <= 14 * p4 p + 4096 * a + 1332) by lia.
  split; [split; [apply Z.even_spec; exists (8 * y0 - 120 * a - 39); lia|split; [split|]; lia]|].
  split; [apply Z.even_spec; exists (40 * a + 14 + 3 * L - 2 * y1); lia|split; lia].
Qed.
Theorem kOf_trips : trips_ok p (startY m0) (landY m0) (kOf m0).
Proof.
  intros i Hi. apply lev_trip. unfold kOf in Hi. pose proof lev_pa. pose proof lev_am.
  pose proof (Nat.div_mod_eq (p-m0-5) 2). lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End counter_level_numbers.

Module counter_level_stop.
Import word_value(Ew, edg) counter_cycle counter_seed counter_level register_late counter_level_numbers.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation k := (kOf m0).
Lemma kOf_par : (2 * k + m0 + (if Nat.even m0 then 4 else 3) = p)%nat.
Proof.
  pose proof (lev_pa m0) as Pa. pose proof (lev_am m0) as Am. unfold kOf.
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2.
  destruct (Nat.even m0) eqn:H; [destruct (proj1 (Nat.even_spec m0) H) as [j Ej]|destruct (proj1 (Nat.odd_spec m0) ltac:(unfold Nat.odd; rewrite H; reflexivity)) as [j Ej]]; lia.
Qed.
Lemma kOf_ge2 : (2 <= k)%nat.
Proof.
  pose proof kOf_par. pose proof (lev_pa m0) as Pa. pose proof (lev_am m0) as Am. destruct (Nat.even m0); lia.
Qed.
(* The parity of the level is a ratio of its two powers. *)
Lemma levK_le : (1 <= m0)%nat -> 1 <= levK m0 /\ (if Nat.even m0 then 64 else 16) * levK m0 <= p4 p.
Proof.
  intro Hm. assert (K1 : 1 <= levK m0) by (pose proof (four_pos (p - m0 - 1)); unfold levK; lia). split; [exact K1|]. rewrite <- (levK_P m0). apply Z.mul_le_mono_nonneg_r; [lia|].
  rewrite (lev_a4 m0). destruct (Nat.even m0) eqn:E; [change 64 with (p4 3)|change 16 with (p4 2)]; apply compare_p4; destruct m0 as [|[|?]]; try discriminate; lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End counter_level_stop.

Module counter_level_sizes.
Import register_late child_behind_parent register_round register_jump word_cell_count register_climb word_block word_value(Ew, edg) counter_level size_level size_costs.
Local Open Scope Z_scope.
(* The digit sum behind the overflow of a visit. *)
Lemma visit_sum m0 : (1 <= m0)%nat -> let p := lp m0 in k1 (2 * p + 4) = 2 * Z.of_nat p + 4.
Proof.
  intros Hm p. pose proof (lp_pk m0 : S p = _) as E. cbn [pk] in E. unfold k1. rewrite word_top.kapZ_eq. destruct (Nat.eq_dec m0 1) as [->|Hm1].
  - apply Z.eqb_eq. vm_cast_no_check (eq_refl true).
  - pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
    pose proof (steady_B (S m0) (2*p+4) ltac:(lia) ltac:(rewrite LpN_S; lia) (2*p+4)%nat 1%N). lia.
Qed.
Lemma Lp6_Z n : Z.of_nat (6 * Lp n) = 6 * LN_ n.
Proof. unfold LN_. rewrite LpN_eq. lia. Qed.
End counter_level_sizes.
