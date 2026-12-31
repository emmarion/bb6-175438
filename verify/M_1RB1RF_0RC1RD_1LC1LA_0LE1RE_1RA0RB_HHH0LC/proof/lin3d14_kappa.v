From L3 Require Import r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3c1_entry.
Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3s7_blk lin3c1_entry.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
(* The two coordinates of qf are affine in the incoming slope. The
   offset reads the number of cells beyond three per digit. *)
Local Open Scope Z_scope.
Fixpoint dig (X : list rt) : nat :=
  match X with [] => 0%nat | Tp :: X' => dig X' | _ :: X' => S (dig X') end.
Fixpoint pw (X : list rt) : Z * Z :=
  match X with
  | [] => (0, 1)
  | x :: X' => let '(v, w) := pw X' in
               match x with Tp => (v - w, w) | T0 => (v, -2 * w) | T1 => (v + 2 * w, -2 * w) end
  end.
Definition cntZ (X : list rt) : Z := Z.of_nat (rl X) - 3 * Z.of_nat (dig X).
Lemma qf_pw X q e : qf X (q, e) = (q + cntZ X + e * fst (pw X), e * snd (pw X)).
Proof.
  unfold cntZ. induction X as [|x X IH].
  - cbn. f_equal; ring.
  - change (qf (x :: X) (q, e)) with (qstep x (qf X (q, e))). rewrite IH. cbn [pw dig rl].
    destruct (pw X) as [v w]. cbn [fst snd].
    destruct x; cbn [qstep fst snd rtl]; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_succ; f_equal; ring.
Qed.
Definition pos (X : list rt) : Z := fst (pw X).
Lemma pw_snd X : snd (pw X) = (-2) ^ Z.of_nat (dig X).
Proof.
  induction X as [|x X IH]; [reflexivity|]. cbn [pw dig]. destruct (pw X) as [v w]. cbn [snd] in IH.
  destruct x; cbn [snd]; rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r by lia; subst w; ring.
Qed.
Lemma q3_pos X : fst (q3 X) = cntZ X + pos X.
Proof. unfold q3, pos. rewrite qf_pw. cbn [fst]. ring. Qed.
Lemma q3_snd X : snd (q3 X) = (-2) ^ Z.of_nat (dig X).
Proof. unfold q3. rewrite qf_pw. cbn [snd]. rewrite pw_snd. ring. Qed.
Lemma pow_m2_inj a b : (-2) ^ Z.of_nat a = (-2) ^ Z.of_nat b -> a = b.
Proof.
  intro H. apply (f_equal Z.abs) in H. rewrite !Z.abs_pow in H. change (Z.abs (-2)) with 2 in H.
  apply Z.pow_inj_r in H; lia.
Qed.
Lemma iterC_q k : forall X T Z0 T' u, iterC k X T = Some (Z0, T', u) -> QT Z0 T' = shiftq (-3 * Z.of_nat k) (QT X T).
Proof.
  induction k as [|k IH]; intros X T Z0 T' u H; cbn [iterC] in H.
  - inversion H; subst. unfold shiftq. destruct (QT Z0 T'). cbn. f_equal. ring.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    apply roundT_q in HR. apply IH in HI. rewrite HI, HR. unfold shiftq. cbn [fst snd]. f_equal. lia.
Qed.
Definition tE1 (T : tailT) : Prop := T = tE \/ T = t1.
Lemma QT_tE1 X T : tE1 T -> QT X T = q3 X.
Proof. intros [-> | ->]; reflexivity. Qed.
Theorem iterC_pos k X T Z0 u : tE1 T -> iterC k X T = Some (Z0, T, u) ->
  pos Z0 = pos X - Z.of_nat u.
Proof.
  intros HT H. pose proof (iterC_q _ _ _ _ _ _ H) as HQ. pose proof (iterC_cells _ _ _ _ _ _ H) as HC.
  rewrite !(QT_tE1 _ _ HT) in HQ.
  pose proof (f_equal fst HQ) as H1. pose proof (f_equal snd HQ) as H2. unfold shiftq in H1, H2. cbn [fst snd] in H1, H2.
  rewrite !q3_snd in H2. apply pow_m2_inj in H2.
  rewrite !q3_pos in H1. unfold cntZ in H1. rewrite H2 in H1. lia.
Qed.
Lemma round_pos X T Y c : tE1 T -> roundT X T = Some (Y, T, c) -> pos Y = pos X - Z.of_nat c.
Proof. intros HT H. apply (iterC_pos 1 X T Y c HT). cbn [iterC]. rewrite H, Nat.add_0_r. reflexivity. Qed.
Local Open Scope nat_scope.
Lemma dg_len' w : length (dg w) = 2 * length w.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Lemma dsum_app A B : dsum (A ++ B) = dsum A + dsum B.
Proof. induction A as [|a A IH]; [reflexivity|]. cbn [app dsum]. rewrite IH. lia. Qed.
Lemma dsum_dg w : N.of_nat (dsum (dg w)) = cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg cellsW]. rewrite dsum_app, Nat2N.inj_add, IH. destruct x; cbn; lia.
Qed.
Definition SW (p : nat) : nat := dsum (dg (blk p (Lp p - 1))).
Lemma len_phiO P s : length (phiO P s) = 2 * P + 3.
Proof. unfold phiO. destruct (_ =? 0); [|destruct (_ <=? _)]; cbn [length]; rewrite length_app, dg_len', blk_len; cbn; lia. Qed.
Lemma dsum_phiO0 P : dsum (phiO P 0) = 4 + SW P.
Proof. unfold phiO, SW. cbn [Nat.eqb]. cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia. Qed.
(* On a digit word the tape position is the value, counted from the middle. *)
Lemma pw_word w : exists v, pw (enc (dg w ++ [0])) = (v, -2 * 4 ^ Z.of_nat (length w))%Z /\
  (3 * v = 3 * Ew w - 4 ^ Z.of_nat (S (length w)) + 4)%Z.
Proof.
  induction w as [|x u (v & E & V)]; [exists 0%Z; split; reflexivity|]. cbn [Ew length]. rewrite !p4S in *.
  destruct x; cbn [dg pdig app enc dt repeat pw edg]; rewrite E; eexists; (split; [f_equal; ring|lia]).
Qed.
Lemma pos_phiO P s : s <= 2 * Lp P ->
  (3 * pos (enc (phiO P s)) = 9 * Z.of_nat s - 3 * Z.of_nat (dsum (phiO P s)) + 8 * 4 ^ Z.of_nat (S P) - 6 * Z.of_nat P + 4)%Z.
Proof.
  intro H. pose proof (Lp_Z P) as L. pose proof (Lp_pos P).
  assert (E : exists h r, phiO P s = [2; h] ++ dg (blk P r) ++ [0] /\ r < Lp P /\ h <= 2 /\ s + h * Lp P = r + 1 + Lp P).
  { unfold phiO. destruct (Nat.eqb_spec s 0) as [->|N]; [exists 2, (Lp P - 1)|destruct (Nat.leb_spec s (Lp P)); [exists 1, (s - 1)|exists 0, (s - Lp P - 1)]];
    (split; [reflexivity|lia]). }
  destruct E as (h & r & -> & Hr & Hh & E). pose proof (ix3 (blk P r)) as I. rewrite ix_blk, blk_len in I by exact Hr.
  rewrite !dsum_app. pose proof (dsum_dg (blk P r)) as D. destruct (pw_word (blk P r)) as (v & W & V). rewrite blk_len, ?p4S in *.
  unfold pos. destruct h as [|[|[|h]]]; [| | |lia]; cbn [enc dt repeat app pw dsum]; rewrite W; cbn [fst]; lia.
Qed.
(* What the odd register s spends before it stands at index 0, whatever its ending. *)
Definition UO (P : nat) (T : tailT) (s : nat) : Z := (pos (enc (phiO P s)) - pos (enc (phiO P 0)))%Z.
Lemma UO_formula P T s : s <= 2 * Lp P ->
  (UO P T s = 3 * Z.of_nat s + Z.of_nat (dsum (phiO P 0)) - Z.of_nat (dsum (phiO P s)))%Z.
Proof. intro H. unfold UO. pose proof (pos_phiO P s H). pose proof (pos_phiO P 0 ltac:(lia)). lia. Qed.
Lemma UO_round P T s s' c : tE1 T -> roundT (enc (phiO P s)) T = Some (enc (phiO P s'), T, c) ->
  (UO P T s' = UO P T s - Z.of_nat c)%Z.
Proof. intros HT H. unfold UO. rewrite (round_pos _ _ _ _ HT H). lia. Qed.
(* From the start of one level to the start of the next. *)
Definition beta (P : nat) : Z := (Z.of_nat (SW (S P)) - 4 * Z.of_nat (SW P) - 6 * Z.of_nat P - 6)%Z.
Lemma Lp_mono k p : Lp p <= Lp (k + p).
Proof. induction k as [|k IH]; [rewrite Nat.add_0_l; lia|]. change (S k + p) with (S (k + p)). cbn [Lp]. lia. Qed.
Theorem arun k : forall p j, 1 <= j -> j + k <= Lp p ->
  blk (k + p) (Lp (k + p) - j) = repeat pA k ++ blk p (Lp p - (j + k)).
Proof.
  induction k as [|k IH]; intros p j Hj Hk.
  - cbn [Nat.add repeat app]. f_equal. lia.
  - pose proof (Lp_mono k p) as Hm. change (S k + p) with (S (k + p)). cbn [Lp].
    rewrite (blkS_A (k + p)) by lia.
    replace (4 * Lp (k + p) + 1 - j - 3 * Lp (k + p) - 2) with (Lp (k + p) - (j + 1)) by lia.
    rewrite (IH p (j + 1)) by lia. cbn [repeat app]. do 3 f_equal. lia.
Qed.
Lemma dsum_dg_repA k w : dsum (dg (repeat pA k ++ w)) = k + dsum (dg w).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app dg pdig app dsum]. rewrite IH. lia. Qed.
Theorem SW_arun k p0 : 1 + k <= Lp p0 -> SW (k + p0) = k + dsum (dg (blk p0 (Lp p0 - (1 + k)))).
Proof. intro H. unfold SW. rewrite (arun k p0 1) by lia. rewrite dsum_dg_repA. reflexivity. Qed.
Definition e (p : nat) : Z := (Z.of_nat (SW p) - Z.of_nat p)%Z.
Definition delta (p : nat) : Z := (2 + Z.of_nat (SW (S p)) - Z.of_nat (SW p))%Z.
Lemma pow4_pow2 n : (4 ^ Z.of_nat n = 2 ^ (2 * Z.of_nat n))%Z.
Proof. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma cells_FO0 P T : cellsF (FO P T) 0 = (6 * P + 9 + 4 + SW P + tlen T)%nat.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiO, dsum_phiO0. lia. Qed.
Lemma six_Lp_power p : (6 * Z.of_nat (Lp p) = 2 ^ Z.of_nat (2 * p + 3) - 2)%Z.
Proof.
  pose proof (Lp_Z p) as L. rewrite pow4_pow2 in L.
  replace (Z.of_nat (2 * p + 3)) with (2 * Z.of_nat (S p) + 1)%Z by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma odd_cells p T s : s <= 2 * Lp p ->
  (UO p T s + Z.of_nat (cellsF (FO p T) s) = 3 * Z.of_nat s + Z.of_nat (cellsF (FO p T) 0))%Z.
Proof. intro H. rewrite (UO_formula p T s H), !cellsF_dsum. cbn [phiF fst snd]. rewrite !len_phiO. lia. Qed.
Lemma UO_used P T s : tE1 T -> s <= 2 * Lp P -> UO P T s = Z.of_nat (usedF (FO P T) s s).
Proof.
  intros HT H. pose proof (odd_cells P T s H) as A. pose proof (usedF_eq (FO P T) s s HT H (le_n _)) as B.
  rewrite Nat.sub_diag in B. lia.
Qed.
(* Each round below the top index reduces credit plus occupied cells
   by three. Express the constant using the next level's initial size
   so both stages of the shed have the same reference point. *)
Lemma odd_balance p T s : s <= 2 * Lp p ->
  (UO p T s + Z.of_nat (cellsF (FO p T) s) + 3 * Z.of_nat (2 * Lp p - s) + 6 =
   2 ^ Z.of_nat (2 * p + 3) - delta p + Z.of_nat (cellsF (FO (S p) T) 0))%Z.
Proof.
  intro Hs. rewrite (odd_cells p T s Hs), !cells_FO0. unfold delta.
  pose proof (six_Lp_power p). lia.
Qed.
Lemma shed_top p T :
  (UO p T (2 * Lp p - 1) = 2 ^ Z.of_nat (2 * p + 3) - delta p)%Z.
Proof.
  pose proof (Lp_pos p).
  pose proof (odd_balance p T (2 * Lp p - 1) ltac:(lia)) as B.
  destruct (shed_next (Some tE) p (or_introl eq_refl)) as (Y & HY1 & HY2 & _).
  unfold encF, phiF in HY2. cbn [endF regD fst snd app] in HY1, HY2.
  pose proof (roundT_cells _ _ _ _ _ (shedO (S p) T)) as C.
  unfold cellsF, encF, phiF in B. cbn [fst snd] in B. rewrite <- HY2 in B. rewrite HY1 in C.
  cbn [rl rtl] in B, C. lia.
Qed.
Theorem cA_eq_cB p :
  (2 * (delta (S p) - beta (S p)) = 9 * Z.of_nat (2 * S p + 3) - 11 + 6 * e (S p))%Z.
Proof.
  unfold beta, delta, e. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
