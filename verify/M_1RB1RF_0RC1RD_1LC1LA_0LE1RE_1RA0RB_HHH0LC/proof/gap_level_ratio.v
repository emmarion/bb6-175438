(* Where the woken register stands at the end of a level: above the last gap on one parity, below it on the other. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent gap_child_numbers register_late size_level.
From L3 Require counter_last_visit.
From L3 Require Import counter_level frozen_word wake_level_end register_size.
Import register_late size_level counter_level frozen_word gap_child_numbers child_behind_parent wake_level_count.
Local Open Scope Z_scope.
Lemma pow_q (p : nat) : 4 * p4 (4 * p + 11) =
  16777216 * (p4 p * p4 p * p4 p * p4 p).
Proof. replace (4 * p + 11)%nat with (11 + (p + p + p + p))%nat by lia. rewrite !p4plus. change (p4 11) with 4194304. ring. Qed.
(* WHERE THE WOKEN REGISTER STANDS. In the unit D = 4 ^ (q+1) the gaps and the register have the same coarse sizes at both
   parities. Its value 4 I + 28 - h behind the last gap h decides what follows: at an odd level it lies between 19/8 D and
   3 D, and the level folds; at an even one it is negative, by at least D / 8192 and at most D / 20, and there is a child.
   An even level needs the exact polynomials. In large levels the part without the gaps of the list tends to - 3/8 D and their part to
   3/8 D less about D / 4084, so a bound on one of them would have to be exact to a thousandth. *)
Theorem level_ratio m0 : (1 <= m0)%nat ->
  let ka := (m0 + 2)%nat in let q := (4 * lp m0 + 11)%nat in let b := Z.of_N (usualNeed (P0K ka) (P0K ka)) in
  let g := gOf ka in let h := hOf ka in let I := stopV m0 - (g - b) in let D := 4 * p4 q in
  let s := 4 * I + 28 - h in
  1000000 * (Z.of_nat q + 1) <= D /\ (b + 12 * Z.of_nat q <= g /\ 11 * g <= D) /\ (g - b) mod 4 = 1 /\
  D <= 100 * I <= 67 * D /\ (D <= 10 * h /\ 8 * h <= D) /\
  if Nat.even m0 then D <= - 8192 * s /\ - 20 * s <= D else 19 * D <= 8 * s <= 24 * D.
Proof.
  intros Hm ka q b g h I D s.
  destruct (share_num m0 Hm) as [W0 A]. destruct (counter_level_stop.levK_le m0 Hm) as [K1 KP].
  destruct (prices m0 Hm) as (Eg & Eb & EV & Eh). pose proof (stop_num m0 Hm) as Y.
  pose proof (counter_level_numbers.lev_pa m0) as Pa. pose proof (counter_visit.P4_big m0) as PL. pose proof (counter_level_numbers.lev_am m0) as Am.
  cbv zeta in W0, A, Eg, Eb, EV, Eh, Y. set (w := growth m0 (listEnd (m0 + 2) - 2)) in *. fold ka b g h in Eg, Eb, Eh. unfold D, q in *. rewrite pow_q. clear D.
  set (P := p4 (lp m0)) in *. set (K := counter_level_numbers.levK m0) in *. set (a := aL m0) in *.
  assert (W : if Nat.even m0 then 120 * P <= 16384 * w /\ 1048576 * w <= 7767 * P else 120 * P <= 65536 * w /\ 1048576 * w <= 2007 * P)
    by (clear - W0 K1 KP; destruct (Nat.even m0); lia). clear W0 K1 KP. clearbody K.
  assert (EY : P * P * (15 * counter_last_visit.stopY m0) = P * P * _) by (rewrite Y; reflexivity).
  (* The ratios of w, a and 1 to P, times each power of P. *)
  assert (B : forall n, 0 <= n -> 0 <= P ^ n /\ 1000000 * P ^ n <= P ^ n * P /\ 0 <= P ^ n * a /\ (if Nat.even m0 then 16384 else 65536) * (3 * (P ^ n * a) + P ^ n) <= P ^ n * P /\
    if Nat.even m0 then 120 * (P ^ n * P) <= 16384 * (P ^ n * w) /\ 1048576 * (P ^ n * w) <= 7767 * (P ^ n * P)
    else 120 * (P ^ n * P) <= 65536 * (P ^ n * w) /\ 1048576 * (P ^ n * w) <= 2007 * (P ^ n * P)).
  { intros n N. pose proof (Z.pow_nonneg P n ltac:(lia)) as X. clear - X W A PL Am. generalize dependent (P ^ n). intros x X.
    assert (M : forall u v, u <= v -> x * u <= x * v) by (intros u v; apply Z.mul_le_mono_nonneg_l, X).
    apply M in PL, A. assert (Ax : x * 0 <= x * a) by (apply M; lia). destruct (Nat.even m0); destruct W as [W0 W1]; apply M in W0, W1; lia. }
  pose proof (B 0 ltac:(lia)) as B0. pose proof (B 1 ltac:(lia)) as B1. pose proof (B 2 ltac:(lia)) as B2. pose proof (B 3 ltac:(lia)) as B3.
  clear B W A PL Y. change (P ^ 0) with 1 in B0. rewrite Z.pow_1_r in B1. change 3 with (Z.succ 2) in B3. rewrite Z.pow_succ_r, Z.pow_2_r in B3 by lia. rewrite Z.pow_2_r in B2.
  assert (M : (g - b) mod 4 = 1) by (clear - Eg Eb; lia).
  assert (EI : 75 * I = 5 * (15 * stopV m0) - 75 * g + 25 * (3 * b)) by (unfold I; clear; lia).
  assert (ES : 4800 * s = 256 * (75 * I) + 134400 - 15 * (320 * h)) by (unfold s; clear; lia).
  rewrite EV, Eg, Eb in EI. rewrite EI, Eh in ES. clearbody s I. clear EV. clearbody P w g b h.
  destruct (Nat.even m0); (split; [clear - Pa B0 B1 B2 B3; lia|]; split; [clear - Pa Eg Eb Am B0 B1 B2 B3; lia|]; split; [exact M|];
    split; [clear - EI EY B0 B1 B2 B3; lia|]; split; [clear - Eh B0 B1 B2 B3; lia|]; clear - ES EY B0 B1 B2 B3; lia).
Qed.
Lemma hcost_le4 q : (frozen_first_round.hcost q <= 4)%nat.
Proof. unfold frozen_first_round.hcost. destruct (snd _); lia. Qed.
Section E.
Variables (m0 : nat).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
(* The child's register freezes behind x blanks. They hold the marker of the pinch, and the value that the left end starts there
   lies between D / 9 and 8 D / 9. *)
Theorem child_room :
  let ka := (m0 + 2)%nat in let p := lp m0 in let b := Z.of_N (usualNeed (P0K ka) (P0K ka)) in
  let g := gOf ka in let I := stopV m0 - (g - b) in let D := 4 * p4 (4 * p + 11) in
  let x := ClE m0 + g + 4 * I - 1 in
  16 * FF (2 * p + 4) <= x + 2 /\ landingAt m0 x mod 4 = 0 /\ D <= 9 * landingAt m0 x < 8 * D.
Proof using Hm He.
  intros ka p b g I D x. assert (Hm1 : (1 <= m0)%nat) by lia.
  destruct (level_ratio m0 Hm1) as (Q0 & (G0 & G1) & GB & (I0 & _) & (_ & H1) & R). rewrite He in R. destruct R as [R _].
  fold ka p b g in Q0, G0, G1, GB, I0, H1, R. fold I D in Q0, G1, I0, H1, R.
  pose proof (ClE_pos m0 Hm1) as C. pose proof (ClE_cap m0 Hm1) as CF. destruct (landing_law m0 Hm1 x) as (EFF & A & B).
  pose proof (time_mod m0 Hm1) as T4. destruct (ClE_mod m0 Hm1) as [c C4]. destruct (prices m0 Hm1) as (_ & Eb & _).
  fold ka b in Eb. assert (B4 : 3 * b mod 4 = 0) by (rewrite Eb; clear; lia).
  pose proof (counter_level_numbers.lev_am m0) as Am. fold p in CF, EFF, A, B.
  rewrite fourS in EFF, B. fold D in EFF, B.
  pose proof (Z.mul_le_mono_nonneg_r 1000 (FF (2 * p + 4)) (FF (2 * p + 4)) ltac:(lia) ltac:(lia)) as Low. rewrite EFF in Low.
  assert (X : 9 * x <= 2 * D + 9 * FF (2 * p + 4) /\ 0 <= x) by (unfold x; clear - G0 G1 I0 H1 R C CF Am Q0 Eb; lia).
  split; [unfold x; clear - G0 I0 C Low Am Q0; lia|]. split; [|clear - B X Low A Am; lia].
  unfold landingAt, readY. fold p. rewrite aL_S, fourS. fold D. unfold x. clearbody b I. unfold D. clear - T4 C4 GB B4. lia.
Qed.
End E.
