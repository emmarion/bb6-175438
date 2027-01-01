(* What a fresh register spends down to each size, and that a price in the right residue class lands. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require machine_rules price_register register_climb register_jump register_round register_size row_gaps size_costs size_level sweep_tape
 visit_landing word_block.
From L3 Require Import row_visit register_size.
Import visit_landing row_visit machine_rules sweep_tape register_round register_jump word_block price_register row_gaps register_climb size_level
 size_costs.
Local Open Scope Z_scope.
Notation UKg := price_register.tollL.
Theorem KR_UKg n : KR n = 3 * UKg n + 8.
Proof. unfold KR, tollL. lia. Qed.
Theorem AP_UKg n : UKg n - AP n = 2 * Z.of_N (LpN n) + 6.
Proof. unfold tollL. lia. Qed.
Lemma UKg_le K i : UKg K <= UKg (K + i).
Proof.
  induction i as [|i IH]; [rewrite Nat.add_0_r; lia|].
  replace (K + S i)%nat with (S (K + i)) by lia. rewrite (toll_gen (K + i)) in IH. rewrite (toll_gen (S (K + i))), LpN_S.
  pose proof (kapG_le 3 (S (K + i))). pose proof (LpN_lin (K + i)). lia.
Qed.
Lemma LpN_diff K : forall j, exists q, Z.of_N (LpN (K + j)) - Z.of_N (LpN K) = q * p4 (S K).
Proof.
  induction j as [|j [q IH]]; [exists 0; rewrite Nat.add_0_r; lia|].
  replace (K + S j)%nat with (S (K + j)) by lia. rewrite LpN_S.
  pose proof (register_size.LpN_Z (K + j)) as E. change (S (K + j)) with (S K + j)%nat in E. rewrite register_size.p4plus in E.
  exists (q + p4 j). lia.
Qed.
(* A price that misses the toll by startBand K has reached the size K. *)
Definition startBand K := (2*Z.of_N (LpN K)+6)%Z.
(* An odd number that passes the sizes from P down to K lands at K when the price there reaches it: a toll is a multiple of 4. *)
Lemma drop_lands P K r : (1 <= P)%nat -> (1 <= K)%nat -> r mod 2 = 1 -> let x := r - UKg P + UKg K in 6 <= x <= AP K + 1 -> Lands K x.
Proof. intros HP HK O x Hx. destruct (register_head.toll_mod4 K HK) as [u U]. destruct (register_head.toll_mod4 P HP) as [u' U']. split; [lia|]. split; [unfold x; lia|lia]. Qed.
(* A register that falls from size K+1 to size K keeps what it lacks of the toll. *)
Lemma falls_one {K d X l R c} : (1 <= K)%nat -> 0 <= UKg (S K) - d -> brings (S K) (UKg (S K) - d) X l R c ->
  exists c', c -[tm]->* c' /\ brings K (UKg K - d) (N.of_nat (6 * Lp (S K) + 2)) (ls l (btoks [X])) R c'.
Proof.
  intros HK Hd C. eexists. split; [exact (brings_fresh (P := S K) ltac:(lia) Hd C)|]. set (r := UKg (S K) - d) in *. set (Y := AP (S K) + 2 - r).
  pose proof (stands_brings (ls l (btoks [X])) R (fresh_stands K Y ltac:(unfold Y; lia))) as F.
  replace (priceOf K Y) with (UKg K - d) in F by (unfold priceOf, Y, r, tollL in *; rewrite LpN_S; lia).
  replace (Z.to_N _) with (N.of_nat (6 * Lp (S K) + 2)) in F by (rewrite (LpN_eq (S K)); lia). exact F.
Qed.
(* So it falls through any number of sizes, and leaves the markers of a whole train. *)
Theorem falls {K d R} : (1 <= K)%nat -> 0 <= UKg K - d -> forall j,
  passesTo (K + j) (UKg (K + j) - d) R (map (fun i => (6 * LpN (K + i))%N) (rev (seq 1 j))) K (UKg K - d) R.
Proof.
  intros HK Hd. induction j as [|j IH].
  - rewrite Nat.add_0_r. apply passes_nil.
  - rewrite seq_S, rev_app_distr. pose proof (UKg_le K (S j)) as Mo. refine (passes_app (passes_one _ _ _ _ _ (UKg (K + j) - d) R _) IH). intros X l c C.
    replace (K + S j)%nat with (S (K + j)) in * by lia. cbn [Nat.add]. rewrite Nat.add_succ_r, LpN_eq. replace (6 * N.of_nat (Lp (S (K + j))) + 2)%N with (N.of_nat (6 * Lp (S (K + j)) + 2)) by lia.
    exact (falls_one (K := (K + j)%nat) (d := d) ltac:(lia) ltac:(lia) C).
Qed.
Local Open Scope nat_scope.
Local Opaque UKg LpN.
(* The deficits D that leave a marker of size K a price between 6 and AP K: from startBand K to endBand K. *)
Definition endBand K := (UKg K-6)%Z.
Lemma band_range K D :
 (6<=UKg K-D<=AP K <-> startBand K<=D<=endBand K)%Z.
Proof. pose proof (AP_UKg K). unfold startBand,endBand. lia. Qed.
Local Transparent UKg LpN.
Lemma separate_exact K :
 (startBand (S K)-endBand K=2*Z.of_nat K+16+Z.of_N (word_block.kapG 3 K))%Z.
Proof.
 unfold startBand,endBand. rewrite (toll_gen K), LpN_S. lia.
Qed.
