From L3 Require Import b2_to_s3_walk r_to_t_count s_frame_to_shed.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3c1_entry.
Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3c3_marker lin3c1_entry.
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
Lemma dig_app X Z0 : dig (X ++ Z0) = (dig X + dig Z0)%nat.
Proof. induction X as [|[] X IH]; cbn [app dig]; lia. Qed.
Lemma dig_repTp k : dig (repeat Tp k) = 0%nat.
Proof. induction k; cbn; auto. Qed.
Lemma dig_dt d : dig (dt d) = 1%nat.
Proof. destruct d as [|k]; cbn [dt]; [reflexivity|]. rewrite dig_app, dig_repTp. reflexivity. Qed.
Lemma dig_enc D : dig (enc D) = length D.
Proof. induction D as [|d D IH]; [reflexivity|]. cbn [enc length]. rewrite dig_app, dig_dt, IH. reflexivity. Qed.
Lemma qf_pw X q e : qf X (q, e) = (q + cntZ X + e * fst (pw X), e * snd (pw X)).
Proof.
  unfold cntZ. induction X as [|x X IH].
  - cbn. f_equal; ring.
  - change (qf (x :: X) (q, e)) with (qstep x (qf X (q, e))). rewrite IH. cbn [pw dig rl].
    destruct (pw X) as [v w]. cbn [fst snd].
    destruct x; cbn [qstep fst snd rtl]; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_succ; f_equal; ring.
Qed.
Local Open Scope nat_scope.
Lemma dg_len' w : length (dg w) = 2 * length w.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Definition Q0 (F : fam) : Z := fst (QT (fst (encF F 0)) (snd (encF F 0))).
Definition Ul (F : fam) (X : list rt) (T : tailT) : Z :=
  (fst (QT X T) - Q0 F + Z.of_nat (cellsF F 0) - Z.of_nat (rl X + tlen T))%Z.
Theorem Ul_round F X T Y T' c : roundT X T = Some (Y, T', c) -> Ul F Y T' = (Ul F X T - Z.of_nat c)%Z.
Proof.
  intro H. pose proof (roundT_q _ _ _ _ _ H) as Hq. pose proof (roundT_cells _ _ _ _ _ H) as Hc.
  unfold Ul. rewrite Hq. unfold shiftq. cbn [fst]. lia.
Qed.
Lemma Ul_iterC F k : forall X T Z T' u, iterC k X T = Some (Z, T', u) -> Ul F Z T' = (Ul F X T - Z.of_nat u)%Z.
Proof.
  induction k as [|k IH]; intros X T Z0 T' u H; cbn [iterC] in H.
  - inversion H; subst. lia.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    rewrite (IH _ _ _ _ _ HI), (Ul_round F _ _ _ _ _ HR). lia.
Qed.
Lemma Ul_zero F : Ul F (fst (encF F 0)) (snd (encF F 0)) = 0%Z.
Proof. unfold Ul, Q0, cellsF. lia. Qed.
Theorem Ul_phi F s : famOK F -> s <= maxS F -> Ul F (fst (encF F s)) (snd (encF F s)) = Z.of_nat (usedF F s s).
Proof.
  intros HF Hs. pose proof (phiF_iterC F s s HF Hs (le_n s)) as H.
  replace (s - s) with 0 in H by lia.
  pose proof (Ul_iterC F _ _ _ _ _ _ H) as H2. rewrite Ul_zero in H2. lia.
Qed.
Definition up (F : fam) : fam :=
  match F with FE P T => FE (S P) T | FO P T => FO (S P) T | FVE P => FVE (S P) | FVO P => FVO (S P) end.
Definition mdig (F : fam) : nat :=
  match F with FE P _ => 2 * P + 2 | FO P _ => 2 * P + 3 | FVE P => 2 * P | FVO P => 2 * P + 1 end.
Definition beta (F : fam) : Z :=
  (4 * Q0 F - Q0 (up F) + Z.of_nat (cellsF (up F) 0) - 4 * Z.of_nat (cellsF F 0) + 9 * Z.of_nat (mdig F)
   + 3 * Z.of_nat (tlen (snd (encF F 0))) - 6)%Z.
Lemma dsum_app A B : dsum (A ++ B) = dsum A + dsum B.
Proof. induction A as [|a A IH]; [reflexivity|]. cbn [app dsum]. rewrite IH. lia. Qed.
Definition SW (p : nat) : nat := dsum (dg (blk p (Lp p - 1))).
Lemma len_phiO P s : length (phiO P s) = 2 * P + 3.
Proof. unfold phiO. destruct (_ =? 0); [|destruct (_ <=? _)]; cbn [length]; rewrite length_app, dg_len', blk_len; cbn; lia. Qed.
Lemma len_phiE P s : length (phiE P s) = 2 * P + 2.
Proof. unfold phiE. cbn [length]. rewrite length_app, dg_len', blk_len. cbn. lia. Qed.
Lemma dsum_phiO0 P : dsum (phiO P 0) = 4 + SW P.
Proof. unfold phiO, SW. cbn [Nat.eqb]. cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia. Qed.
Lemma Q0_FO P T : T = tE \/ T = t1 -> (3 * Q0 (FO P T) = 8 * 4 ^ Z.of_nat (S P) - 6 * Z.of_nat (S P) + 10)%Z.
Proof. intro HT. unfold Q0, encF, phiF. cbn [fst snd]. rewrite (QO P 0 T HT) by lia. lia. Qed.
Theorem beta_FO P T : T = tE \/ T = t1 ->
  beta (FO P T) = (3 * (5 - Z.of_nat (2 * P + 3)) + Z.of_nat (4 + SW (S P)) - 4 * Z.of_nat (4 + SW P))%Z.
Proof.
  intro HT. unfold beta. cbn [up mdig]. pose proof (Q0_FO P T HT) as H1. pose proof (Q0_FO (S P) T HT) as H2.
  rewrite !cellsF_dsum. cbn [phiF fst snd encF]. rewrite !len_phiO, !dsum_phiO0.
  rewrite !Nat2Z.inj_succ, Z.pow_succ_r in H2 by lia. rewrite Nat2Z.inj_succ in H1.
  rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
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
Lemma dsum_dg_le w : dsum (dg w) <= 3 * length w.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [dg length]. rewrite dsum_app. destruct x; cbn [pdig dsum]; lia. Qed.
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
Lemma odd_cells p T s : T = tE \/ T = t1 -> s <= 2 * Lp p ->
  (Ul (FO p T) (enc (phiO p s)) T + Z.of_nat (cellsF (FO p T) s) =
   3 * Z.of_nat s + Z.of_nat (cellsF (FO p T) 0))%Z.
Proof.
  intros HT Hs. pose proof (Ul_phi (FO p T) s HT Hs) as U.
  unfold encF, phiF in U. cbn [fst snd] in U. rewrite U.
  pose proof (usedF_eq (FO p T) s s HT Hs (le_n _)) as C. rewrite Nat.sub_diag in C. lia.
Qed.
(* Each round below the top index reduces credit plus occupied cells
   by three. Express the constant using the next level's initial size
   so both stages of the shed have the same reference point. *)
Lemma odd_balance p T s : T = tE \/ T = t1 -> s <= 2 * Lp p ->
  (Ul (FO p T) (enc (phiO p s)) T + Z.of_nat (cellsF (FO p T) s) + 3 * Z.of_nat (2 * Lp p - s) + 6 =
   2 ^ Z.of_nat (2 * p + 3) - delta p + Z.of_nat (cellsF (FO (S p) T) 0))%Z.
Proof.
  intros HT Hs. rewrite (odd_cells p T s HT Hs), !cells_FO0. unfold delta.
  pose proof (six_Lp_power p). lia.
Qed.
Lemma shed_top p T : T = tE \/ T = t1 ->
  (Ul (FO p T) (enc (phiO p (2 * Lp p - 1))) T = 2 ^ Z.of_nat (2 * p + 3) - delta p)%Z.
Proof.
  intro HT. pose proof (Lp_pos p).
  pose proof (odd_balance p T (2 * Lp p - 1) HT ltac:(lia)) as B.
  destruct (shed_out_split p) as (Y & HY1 & HY2).
  pose proof (roundT_cells _ _ _ _ _ (shedO (S p) T)) as C.
  unfold cellsF, encF, phiF in B. cbn [fst snd] in B. rewrite <- HY2 in B. rewrite HY1 in C.
  cbn [rl rtl] in B, C. rewrite <- HY2. lia.
Qed.
Theorem shed_margin p T G l0 n r : T = tE \/ T = t1 -> 1 <= p ->
  exists c,
    cfgR l0 n (enc (phiO (S p) 0)) (tc T *> [S0]^^(c + G) *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + n)) 2 (enc (phiO p (2 * Lp p - 2))) (tc T *> [S0]^^G *> r) /\
    (Z.of_nat G - Ul (FO p T) (enc (phiO p (2 * Lp p - 2))) T
       = Z.of_nat (c + G) - (2 ^ Z.of_nat (2 * p + 3) - delta p))%Z.
Proof.
  intros HT Hp. destruct (shed_out_split p) as (Y & HY1 & HY2).
  pose proof (Lp_ge5 p Hp) as Hl.
  destruct (conjO p (2 * Lp p - 1) T HT ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  exists c. split.
  - rewrite <- HY2 in Hc. eapply progress_trans.
    + exact (shedO_machine (S p) T l0 n ([S0]^^(c + G) *> r)).
    + rewrite HY1, zeros_add. exact (shedT_sound l0 (3 + n) Y _ T T c ([S0]^^G *> r) Hc).
  - rewrite (Ul_round (FO p T) _ _ _ _ _ Hc), (shed_top p T HT). lia.
Qed.
Theorem cA_eq_cB p T : T = tE \/ T = t1 ->
  (delta (S p) - beta (FO (S p) T) = 4 * delta p - beta (FO p T))%Z /\
  (2 * (delta (S p) - beta (FO (S p) T)) = 9 * Z.of_nat (2 * S p + 3) - 11 + 6 * e (S p))%Z.
Proof.
  intro HT. rewrite !(beta_FO _ T HT). unfold delta, e. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
