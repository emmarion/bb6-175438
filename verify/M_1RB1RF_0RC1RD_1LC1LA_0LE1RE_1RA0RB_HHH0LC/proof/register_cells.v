(* The number of cells of a register, a train and a frozen word, and the step of a register that counts them. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require register_state train_left.
From L3 Require Import frozen_word.
Import ListNotations.
Import word_block sweep_round register_round tape_walk train_left contact_child_words register_head sweep_tape register_jump frozen_word
 register_state tape_width.
Local Open Scope nat_scope.
Definition cl (k : kd) (Hd : list nat) (W : list ps) : nat := rl (rin (isV k) Hd W) + tlen (tin (isV k) (kT k) W).
Lemma kT_ok k : kT k = tE \/ kT k = t1.
Proof. destruct k; cbn; auto. Qed.
Lemma cl_P k Hd W : k <> KV -> hok Hd = true -> cl k Hd W = 6 * length W + N.to_nat (cellsW W) + 8 + hc Hd + tlen (kT k).
Proof. intros Hk HH. unfold cl. destruct k; [| |congruence]; cbn [isV kT rin tin]; rewrite (rl_regP Hd W HH); reflexivity. Qed.
Definition tofs (k : kd) : Z := match k with KE => (-3)%Z | K1 => (-4)%Z | KV => 1%Z end.
(* The offset is the only part of the length depending on the carrier. *)
Lemma cl_offset k Hd W : hok Hd=true -> W<>[] ->
  (Z.of_nat (cl k Hd W) + tofs k =
   6*Z.of_nat (length W) + Z.of_N (cellsW W) + 5 + Z.of_nat (hc Hd))%Z.
Proof.
  intros A N. destruct k;cbn [tofs].
  - rewrite cl_P by (discriminate || assumption). cbn [tlen tc kT length]. lia.
  - rewrite cl_P by (discriminate || assumption). cbn [tlen tc kT length]. lia.
  - unfold cl. cbn [isV rin tin]. rewrite (rl_regV Hd W A N). lia.
Qed.
Fixpoint trainL (Hs : list nat) : list sym := match Hs with [] => [] | H :: t => mk6 ++ [S0]^^H ++ trainL t end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|H t IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint tlenN (hs : list N) : nat := match hs with [] => 0 | h :: t => (6 + N.to_nat h) + tlenN t end.
Lemma trainL_len hs : length (trainL (map N.to_nat hs)) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [map trainL tlenN]. rewrite !length_app, len_p1, IH. reflexivity. Qed.
(* The cells of the train of a register of size p, and their closed form *)
Notation trainMass p := (tlenN (dtsN p)).
Lemma mass_formula p : (3 * Z.of_nat (trainMass p) = 8 * (p4 p - 1) + 12 * Z.of_nat p)%Z.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN tlenN]. pose proof (register_size.L_A p). rewrite fourS. lia. Qed.
(* An object is a word of known length in front of any tape. *)
Definition isWord (obj : side -> side) (len : nat) : Prop := exists w : list sym, (forall r, obj r = w *> r) /\ length w = len.
Lemma word_app o1 a1 o2 a2 : isWord o1 a1 -> isWord o2 a2 -> isWord (fun r => o1 (o2 r)) (a1 + a2).
Proof. intros (w1 & E1 & <-) (w2 & E2 & <-). exists (w1 ++ w2). split; [intro r; rewrite E1, E2, Str_app_assoc; reflexivity|apply length_app]. Qed.
Lemma word_id : isWord (fun r => r) 0.
Proof. exists (@nil sym). split; reflexivity. Qed.
Lemma word_gap x : isWord (fun r => [S0]^^x *> r) x.
Proof. exists ([S0]^^x). exact (conj (fun r => eq_refl) (len_p1 S0 x)). Qed.
Lemma word_mark x : isWord (fun r => mk6 *> [S0]^^x *> r) (6 + x).
Proof. exact (word_app _ _ _ _ (ex_intro _ mk6 (conj (fun r => eq_refl) eq_refl)) (word_gap x)). Qed.
Lemma word_fz p : isWord (fzB p) (fzcl p + 6).
Proof.
  exists ([S1]^^7 ++ flat (T1 :: fzr p)). split; [intro r; unfold fzB; rewrite rs_flat, !Str_app_assoc; reflexivity|].
  rewrite length_app, flat_len, len_p1, fzcl_eq. cbn [rl rtl]. lia.
Qed.
Lemma word_fzB p x : isWord (fun r => fzB p ([S0]^^x *> r)) (fzcl p + x + 6).
Proof. replace (fzcl p + x + 6) with (fzcl p + 6 + x) by lia. exact (word_app _ _ _ _ (word_fz p) (word_gap x)). Qed.
Lemma word_train w p g : isWord (train w p g) (tlenN (dtsN p) + (length (cells w) + g)).
Proof.
  exists (trainL (dts p) ++ cells w ++ [S0]^^g). split; [intro r; unfold train; rewrite trainR_L, !Str_app_assoc; reflexivity|].
  rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity.
Qed.
Lemma room_Z p : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p).
Proof. rewrite LpN_eq. lia. Qed.
(* the numbers of the step functions as numbers in nat *)
Ltac nz := rewrite ?p4_eq, ?fourS, ?room_Z in *.
