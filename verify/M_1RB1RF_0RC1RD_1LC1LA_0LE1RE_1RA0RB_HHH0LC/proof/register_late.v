(* The last part of a register's life at a marker: it climbs through the letters D, turns, and sheds. *)
From Coq Require Import ZArith Lia.
From L3 Require register_climb register_round train_left.
Import register_round register_climb.
Local Open Scope Z_scope.
(* The numbers of level m, all from the length a of its word. *)
Definition aL (m : nat) : Z := Z.of_nat (Lp m).
(* The size of the registers of level m: one letter less than pk (S m). *)
Definition lp (m : nat) : nat := (pk (S m) - 1)%nat.
Lemma lp_pk m : S (lp m) = pk (S m).
Proof. unfold lp. cbn [pk]. lia. Qed.
Lemma lp_S m : lp (S m) = (4 * lp m + 10)%nat.
Proof. pose proof (lp_pk m). pose proof (lp_pk (S m)). cbn [pk Lp] in *. lia. Qed.
(* THE PRICES OF THE ROUND TRIPS. A counter has a start price w and a constant s. Each round trip multiplies the distance to a fixed price by 16. *)
Fixpoint price (w s : Z) (i : nat) : Z := match i with O => w | S j => 16 * price w s j - 3 * s + 6 end.
Lemma price_closed w s i : 15 * price w s i = (15 * w - 3 * s + 6) * 16 ^ Z.of_nat i + 3 * s - 6.
Proof. induction i as [|i IH]; [change (16 ^ Z.of_nat 0) with 1|rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia]; cbn [price]; lia. Qed.
(* At a level: visit j has the price 4 visitY j + 24 4^p, and round trip i the price visitY (S i). *)
Definition startY (m : nat) : Z := 40 * aL m + 19.
Definition landY (m : nat) : Z := 80 * aL m + 28.
Definition visitY (m : nat) : nat -> Z := price (startY m) (landY m).
Lemma visitY_S m i : visitY m (S i) = 16 * visitY m i - 240 * aL m - 78.
Proof. unfold visitY. cbn [price]. unfold landY. lia. Qed.
(* Fifteen times this price is its moving part, which grows by 16 with each visit, and a constant of the level. *)
Definition growth (m i : nat) : Z := (360 * aL m + 207) * 16 ^ Z.of_nat i.
Lemma growth_S m i : growth m (S i) = 16 * growth m i.
Proof. unfold growth. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Lemma visitY_15 m i : 15 * visitY m i = growth m i + 240 * aL m + 78.
Proof. unfold visitY, growth. rewrite price_closed. unfold startY, landY. lia. Qed.
Lemma visitY_pos m i : startY m <= visitY m i.
Proof. assert (0 <= aL m) by (unfold aL; lia). unfold startY. induction i as [|i IH]; [reflexivity|]. rewrite visitY_S. lia. Qed.
(* The price at which the table of level m reads its own time, and the token of the return. *)
Definition readY (m : nat) : Z := 40 * aL m + 13.
Definition tokB1Z (m : nat) : Z := 6 * Z.of_N (register_jump.LpN (pk (S m))) - 240 * aL m - 148.
Lemma aL_S m : aL (S m) = 4 * aL m + 1.
Proof. unfold aL. cbn [Lp]. lia. Qed.
(* The child of a level reads its own time at the price 2 s - 3, where s is the constant of the level. *)
Lemma readY_S m : readY (S m) = 2 * landY m - 3.
Proof. unfold readY, landY. rewrite aL_S. lia. Qed.
