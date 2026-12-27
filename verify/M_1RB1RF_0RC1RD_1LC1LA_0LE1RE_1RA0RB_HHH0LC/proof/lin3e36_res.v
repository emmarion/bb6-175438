From L3 Require Import e19_to_e21_chk e21_to_e36_cells e26_to_e485_digits e35_to_e36_word.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk lin3e19_can lin3e19_cert lin3e35_kap lin3e36_ar.
Import lin3b1_jump lin3s7_blk lin3e19_can lin3e19_cert lin3e21_pass lin3e21_res lin3e21_chk lin3e21_reg lin3e35_kap lin3e35_cst lin3e35_hcr
 lin3e36_word lin3e36_cells lin3e36_ar.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation WK ka := (2 ^ N.of_nat (PbK ka)).
Definition uK (ka : nat) : N := 4 ^ N.of_nat ka.
Definition cK (ka : nat) : N := 348 + 120 * uK ka.
Fixpoint Ai (i : nat) : N := match i with O => 0 | S i' => 16 * Ai i' + 3 end.
Definition GK (ka i : nat) : N := 2 * cK ka * WK ka * 16 ^ N.of_nat i + cK ka * Ai i + 61 - (2 * WK ka + 29 * lK ka).
Definition i0K (ka : nat) : nat := (ka / 2 + 2)%nat.
Definition rK (ka : nat) : nat := if Nat.odd ka then 1%nat else 0%nat.
Definition kcK (ka : nat) : Z :=
  (7 * Z.of_nat (P0K ka) + 15 - (if Nat.odd ka then Z.of_nat ((ka - 3) / 2) else Z.of_nat (ka / 2)))%Z.
Definition wK (ka : nat) : nat := N.to_nat (46 * LpN (ka - 2) + 14).
Definition kaP (od : bool) (n : nat) : nat := if od then (2 * n + 3)%nat else (2 * n + 4)%nat.
Lemma ka_cases ka : (3 <= ka)%nat -> exists od n, ka = kaP od n.
Proof.
  intro H. destruct (Nat.Even_or_Odd ka) as [[m Hm]|[m Hm]].
  - exists false, (m - 2)%nat. unfold kaP. lia.
  - exists true, (m - 1)%nat. unfold kaP. lia.
Qed.
Lemma odd_P od n : Nat.odd (kaP od n) = od.
Proof.
  destruct od; unfold kaP.
  - apply Nat.odd_spec. exists (n + 1)%nat. lia.
  - rewrite <- Nat.negb_even. replace (Nat.even (2 * n + 4)) with true; [reflexivity|].
    symmetry. apply Nat.even_spec. exists (n + 2)%nat. lia.
Qed.
Lemma i0_P od n : i0K (kaP od n) = if od then (n + 3)%nat else (n + 4)%nat.
Proof.
  unfold i0K. destruct od.
  - replace (kaP true n / 2)%nat with (n + 1)%nat; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 1%nat); lia.
  - replace (kaP false n / 2)%nat with (n + 2)%nat; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 0%nat); lia.
Qed.
Lemma kc_P od n : kcK (kaP od n) = (7 * Z.of_nat (P0K (kaP od n)) + 15 + (if od then - Z.of_nat n else - 2 - Z.of_nat n))%Z.
Proof.
  unfold kcK. rewrite odd_P. destruct od.
  - replace ((kaP true n - 3) / 2)%nat with n; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 0%nat); lia.
  - replace (kaP false n / 2)%nat with (n + 2)%nat; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 0%nat); lia.
Qed.
Lemma pow16_4 i : 16 ^ N.of_nat i = p4 (2 * i).
Proof. replace 16 with (N.pow 4 2) by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia. Qed.
Lemma pow4_2 a : p4 a = 2 ^ N.of_nat (2 * a).
Proof. replace 4 with (N.pow 2 2) at 1 by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia. Qed.
Lemma Ai_5 i : 5 * Ai i + 1 = 16 ^ N.of_nat i.
Proof.
  induction i as [|i IH]; [reflexivity|]. cbn [Ai]. replace (N.of_nat (S i)) with (N.succ (N.of_nat i)) by lia.
  rewrite N.pow_succ_r'. lia.
Qed.
Lemma u_P (od : bool) n : p4 (2 * (n + 2)) = (if od then 4 else 1) * uK (kaP od n).
Proof.
  unfold uK, kaP. destruct od.
  - replace (2 * (n + 2))%nat with (S (2 * n + 3)) by lia. rewrite pow4_S. reflexivity.
  - replace (2 * (n + 2))%nat with (2 * n + 4)%nat by lia. lia.
Qed.
Lemma E0_P (od : bool) n : 16 ^ N.of_nat (i0K (kaP od n)) = 64 * (if od then 1 else 4) * uK (kaP od n).
Proof.
  rewrite i0_P, pow16_4. unfold uK, kaP. destruct od.
  - replace (2 * (n + 3))%nat with (3 + (2 * n + 3))%nat by lia. rewrite p4_add. change (p4 3) with 64. lia.
  - replace (2 * (n + 4))%nat with (4 + (2 * n + 4))%nat by lia. rewrite p4_add. change (p4 4) with 256. lia.
Qed.
Lemma M_u ka : p4 (S (ka + 3)) = 256 * uK ka.
Proof. unfold uK. replace (S (ka + 3)) with (4 + ka)%nat by lia. rewrite p4_add. reflexivity. Qed.
Lemma jW_P (od : bool) n : jW od (n + 2) = (kaP od n + 3)%nat.
Proof. unfold jW, kaP. destruct od; lia. Qed.
Lemma lK_P (od : bool) n : lK (kaP od n) = lr (if od then 21 else 85) n.
Proof.
  induction n as [|n IH]; [destruct od; reflexivity|]. cbn [lr]. rewrite <- IH. unfold lK, kaP.
  destruct od.
  - replace (2 * S n + 3 - 1)%nat with (S (S (2 * n + 3 - 1))) by lia. rewrite !LpN_S. lia.
  - replace (2 * S n + 4 - 1)%nat with (S (S (2 * n + 4 - 1))) by lia. rewrite !LpN_S. lia.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := P0K ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Lemma lK_ge : 21 <= lK ka.
Proof.
  unfold lK. replace (ka - 1)%nat with ((ka - 3) + 2)%nat by lia. generalize (ka - 3)%nat. intro a.
  induction a as [|a IH]; [cbn; lia|]. cbn [Nat.add]. rewrite LpN_S. lia.
Qed.
Lemma lK_lin : 4 * N.of_nat ka <= lK ka + 3.
Proof. unfold lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma Pb_val : N.of_nat (PbK ka) = 23 * lK ka + 5.
Proof. unfold PbK, P0K. lia. Qed.
Lemma Pb_w : PbK ka = (2 * wK ka)%nat.
Proof.
  apply Nat2N.inj. rewrite Pb_val. unfold wK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia.
Qed.
Lemma W_sq : p4 (PbK ka) = WK ka * WK ka.
Proof. rewrite pow4_2, <- N.pow_add_r. f_equal. lia. Qed.
Lemma W_w : p4 (S (wK ka)) = 4 * WK ka.
Proof. rewrite pow4_S, pow4_2, <- Pb_w. reflexivity. Qed.
Lemma W_M : exists W', WK ka = p4 (S (ka + 3)) * W'.
Proof.
  pose proof Pb_val as E. pose proof lK_lin as L.
  exists (2 ^ N.of_nat (PbK ka - 2 * S (ka + 3))). rewrite pow4_2, <- N.pow_add_r. f_equal. lia.
Qed.
Lemma W_sz x : (4 * x + 2 * ka + 8 <= PbK ka)%nat -> 256 * (uK ka * 16 ^ N.of_nat x) <= WK ka.
Proof.
  intro H. unfold uK. rewrite pow16_4, !pow4_2. change 256 with (2 ^ 8). rewrite <- !N.pow_add_r.
  apply N.pow_le_mono_r; lia.
Qed.
Lemma u_W : uK ka <= WK ka.
Proof.
  pose proof Pb_val as E. pose proof lK_lin as L. unfold uK. rewrite pow4_2. apply N.pow_le_mono_r; lia.
Qed.
Lemma uZ : Z.of_N (uK ka) = (3 * l + 1)%Z.
Proof. unfold uK, l. rewrite <- (lK_4 ka ltac:(lia)). lia. Qed.
Lemma lZ : (21 <= l)%Z.
Proof. unfold l. pose proof lK_ge. lia. Qed.
Lemma PZ : Z.of_nat P = (23 * l + 4)%Z.
Proof. unfold P, P0K, l. lia. Qed.
Lemma WWZ : (4 ^ Z.of_nat (S P) = W * W)%Z.
Proof. unfold W. rewrite <- N2Z.inj_mul, <- W_sq, p4_Zr. reflexivity. Qed.
Lemma CzZ : Cz P = Czz l W.
Proof.
  unfold P. rewrite (Cz_K ka Hk). fold P. pose proof (pow4_L P) as E. rewrite WWZ in E. unfold Czz. rewrite <- PZ. lia.
Qed.
Lemma dZ : Z.of_N (dK ka) = dz l W.
Proof.
  rewrite dK_Z. unfold dz, W. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2%Z.
  rewrite (lK_Z ka ltac:(lia)). reflexivity.
Qed.
Lemma cZ : Z.of_N (cK ka) = cz l.
Proof. unfold cK, cz. rewrite N2Z.inj_add, N2Z.inj_mul, uZ. reflexivity. Qed.
Lemma WuZ : (3 * l + 1 <= W)%Z.
Proof. rewrite <- uZ. unfold W. pose proof u_W. lia. Qed.
Lemma GKZ i : Z.of_N (GK ka i) = Gz l W (Z.of_N (16 ^ N.of_nat i)) (Z.of_N (Ai i)).
Proof.
  assert (HE : (1 <= Z.of_N (16 ^ N.of_nat i))%Z) by (pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)); lia).
  pose proof (Gz_pos l W _ (Z.of_N (Ai i)) lZ HE ltac:(lia) WuZ) as HG.
  unfold GK. unfold Gz in *. rewrite <- cZ in *. unfold W, l in *.
  rewrite N2Z.inj_sub; [rewrite !N2Z.inj_add, !N2Z.inj_mul; change (Z.of_N 2) with 2%Z; change (Z.of_N 29) with 29%Z; change (Z.of_N 61) with 61%Z; lia|].
  apply N2Z.inj_le. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 2) with 2%Z. change (Z.of_N 29) with 29%Z. change (Z.of_N 61) with 61%Z. lia.
Qed.
Lemma gk_GK i : forall k, gk (dK ka) (GK ka i) k = GK ka (i + k).
Proof.
  induction k as [|k IH]; [rewrite Nat.add_0_r; reflexivity|]. cbn [gk]. rewrite IH.
  apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, !GKZ, dZ. change (Z.of_N 16) with 16%Z. rewrite Gz_step.
  replace (i + S k)%nat with (S (i + k)) by lia. cbn [Ai].
  replace (N.of_nat (S (i + k))) with (N.succ (N.of_nat (i + k))) by lia. rewrite N.pow_succ_r'.
  rewrite N2Z.inj_add, !N2Z.inj_mul. reflexivity.
Qed.
End Kappa.
Lemma resB0_intro P j k0 d G0 n m :
  (1 <= P)%nat -> (0 <= Cz P)%Z -> 1 <= G0 -> (15 * G0 + d) mod p4 (S j) = 0 -> gk d G0 n <= Cn P ->
  Cn P - G0 < 2 * p4 (S P) -> passB P j ((Cn P - G0) mod p4 (S j)) = true -> (S m <= n)%nat ->
  (0 <= Qh P d G0 0)%Z -> (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z ->
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true -> resB0 P j k0 d G0 n m = true.
Proof.
  intros A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11. unfold resB0. cbv zeta. fold (Cn P).
  change (QhC P d (Cz P) G0) with (Qh P d G0 0). change (QhC P d (Cz P) (gk d G0 m)) with (Qh P d G0 m).
  rewrite A7, A11.
  rewrite (proj2 (Nat.leb_le _ _) A1), (proj2 (Z.leb_le _ _) A2), (proj2 (N.leb_le _ _) A3), (proj2 (N.eqb_eq _ _) A4),
    (proj2 (N.leb_le _ _) A5), (proj2 (N.ltb_lt _ _) A6), (proj2 (Nat.leb_le _ _) A8), (proj2 (Z.leb_le _ _) A9),
    (proj2 (Z.leb_le _ _) A10). reflexivity.
Qed.
Lemma ir_aux (od : bool) n : ((if od then n + 3 else n + 4) + (if od then 1 else 0) = n + 4)%nat.
Proof. destruct od; lia. Qed.
Lemma if_1 (od : bool) : (if od then 1%nat else 0%nat) = 1%nat -> od = true.
Proof. destruct od; [reflexivity|discriminate]. Qed.
Lemma if_le1 (od : bool) : ((if od then 1 else 0) <= 1)%nat.
Proof. destruct od; lia. Qed.
Lemma exc_X0 (od : bool) n : exc (if od then Xo n else Xe n) = (if od then - Z.of_nat n else - 2 - Z.of_nat n)%Z.
Proof. destruct od; [apply exc_Xo | apply exc_Xe]. Qed.
Lemma X0_aux (od : bool) n : 5 * (if od then Xo n else Xe n) + 5 * (64 * lr (if od then 21 else 85) n + 27) + 1 = 16 ^ N.of_nat (n + 4).
Proof.
  rewrite Nat2N.inj_add, N.pow_add_r. change (16 ^ N.of_nat 4) with 65536. destruct od.
  - pose proof (Xr_eq 11736 21 65536 1 eq_refl n) as H. unfold Xo. rewrite H. lia.
  - pose proof (Xr_eq 7640 85 65536 1 eq_refl n) as H. unfold Xe. rewrite H. lia.
Qed.
Section Main.
Variables (od : bool) (n nn : nat).
Let ka := kaP od n.
Hypothesis Hnn : (1 <= nn)%nat.
Hypothesis Hsz : (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat.
Let P := P0K ka.
Let j := (ka + 3)%nat.
Let d := dK ka.
Let i0 := i0K ka.
Let G0 := GK ka i0.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Let Ez (i : nat) := Z.of_N (16 ^ N.of_nat i).
Let Az (i : nat) := Z.of_N (Ai i).
Let T := Tv (wYK od (n + 2)).
Lemma Hk : (3 <= ka)%nat.
Proof. unfold ka, kaP. destruct od; lia. Qed.
Lemma Hj : j = jW od (n + 2).
Proof. unfold j, ka. symmetry. apply jW_P. Qed.
Lemma HAz i : (5 * Az i + 1 = Ez i)%Z.
Proof. unfold Az, Ez. rewrite <- (Ai_5 i). lia. Qed.
Lemma HEz1 i : (1 <= Ez i)%Z.
Proof. unfold Ez. pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)). lia. Qed.
Lemma HEzS i : (Ez (S i) = 16 * Ez i)%Z.
Proof. unfold Ez. replace (N.of_nat (S i)) with (N.succ (N.of_nat i)) by lia. rewrite N.pow_succ_r'. lia. Qed.
Lemma szZ x : (x <= i0 + nn)%nat -> (256 * ((3 * l + 1) * Ez x) <= W)%Z.
Proof.
  intro Hx. pose proof (W_sz ka Hk x ltac:(unfold i0 in Hx; lia)) as H. unfold l. rewrite <- (uZ ka Hk). unfold W, Ez. lia.
Qed.
Lemma HE0 : (Ez i0 = 64 * (if od then 1 else 4) * (3 * l + 1))%Z.
Proof.
  unfold Ez, i0, ka. rewrite E0_P. fold ka. unfold l. rewrite <- (uZ ka Hk). destruct od; lia.
Qed.
Lemma GZ k : Z.of_N (gk d G0 k) = Gz l W (Ez (i0 + k)) (Az (i0 + k)).
Proof. unfold d, G0. rewrite (gk_GK ka Hk). apply (GKZ ka Hk). Qed.
Lemma G1 k : (1 <= Gz l W (Ez k) (Az k))%Z.
Proof. apply Gz_pos; [apply (lZ ka Hk) | apply HEz1 | unfold Az; lia | apply (WuZ ka Hk)]. Qed.
Lemma GC k : (k <= nn)%nat -> (Gz l W (Ez (i0 + k)) (Az (i0 + k)) <= Czz l W)%Z.
Proof. intro H. apply sz_gmax; [apply (lZ ka Hk) | apply HEz1 | apply HAz | apply szZ; lia]. Qed.
Lemma C0 : (0 <= Cz P)%Z.
Proof. unfold P. rewrite (CzZ ka Hk). pose proof (GC 0 ltac:(lia)). pose proof (G1 (i0 + 0)). fold l W. lia. Qed.
Lemma CnZ : Z.of_N (Cn P) = Czz l W.
Proof. unfold Cn. rewrite Z2N.id by exact C0. apply (CzZ ka Hk). Qed.
Lemma gC k : (k <= nn)%nat -> gk d G0 k <= Cn P.
Proof. intro H. apply N2Z.inj_le. rewrite GZ, CnZ. apply GC. exact H. Qed.
Lemma QhZ a : Qh P d G0 a = Qz l W (Ez (i0 + a)) (Az (i0 + a)).
Proof.
  unfold Qh. rewrite GZ. unfold d. rewrite (dZ ka Hk). unfold P. rewrite (CzZ ka Hk), (WWZ ka Hk). reflexivity.
Qed.
Lemma MZ : Z.of_N (p4 (S j)) = (256 * (3 * l + 1))%Z.
Proof. unfold j. rewrite M_u, N2Z.inj_mul, (uZ ka Hk). reflexivity. Qed.
Lemma MZ' : (4 ^ Z.of_nat (S j) = 256 * (3 * l + 1))%Z.
Proof. rewrite <- MZ, p4_Zr. reflexivity. Qed.
Lemma HT : (15 * Z.of_N T + 16 = (160 + 256 * (if od then 9 else 6)) * (3 * l + 1))%Z.
Proof.
  pose proof (wY_Tv od (n + 2)) as H. rewrite (u_P od n) in H. fold ka in H. fold T in H.
  unfold l. rewrite <- (uZ ka Hk). destruct od; lia.
Qed.
Lemma HTlt : (0 <= Z.of_N T < 4 ^ Z.of_nat (S j))%Z.
Proof.
  pose proof (Tv_lt (wYK od (n + 2))) as H. rewrite wY_len, <- Hj in H. fold T in H.
  rewrite <- p4_Zr. lia.
Qed.
Lemma win_ex : exists t t', (15 * (Czz l W - Gz l W (Ez i0) (Az i0) - Z.of_N T) = 4 ^ Z.of_nat (S j) * t)%Z /\
                           (15 * (Qz l W (Ez i0) (Az i0) - Z.of_N T) = 4 ^ Z.of_nat (S j) * t')%Z.
Proof.
  destruct (W_M ka Hk) as [W' HW'].
  assert (HW : (W = 256 * (3 * l + 1) * Z.of_N W')%Z).
  { unfold W. rewrite HW'. fold j. rewrite N2Z.inj_mul, MZ. reflexivity. }
  pose proof (win_div l W (Z.of_N W') (Ez i0) (Az i0) (Z.of_N T) _ _ (HAz i0) HE0 HW HT) as E1.
  pose proof (Gz_divM l W (Ez i0) (Az i0) _ (HAz i0) HE0) as E2.
  eexists. eexists. split; [rewrite MZ'; exact E1|].
  rewrite Qz_div, E1, E2, MZ'. rewrite HW at 5.
  instantiate (1 := (30 * Z.of_N W' * (W + 1) - 9 * (if od then 1 else 4) * (29 + 10 * (3 * l + 1)) * (10 * W + 1) - (if od then 9 else 6)
                     + 30 * (9 * (if od then 1 else 4) * (29 + 10 * (3 * l + 1)) * (10 * W + 1)) - 30 * (Z.of_N W' * W))%Z).
  ring.
Qed.
Lemma L_win : (Cn P - G0) mod p4 (S j) = T.
Proof.
  destruct win_ex as (t & _ & E & _).
  assert (HG : G0 <= Cn P) by (apply (gC 0); (clear - Hnn;lia)).
  apply N2Z.inj. rewrite N2Z.inj_mod. rewrite (N2Z.inj_sub _ _ HG). rewrite CnZ.
  change G0 with (gk d G0 0). rewrite GZ, Nat.add_0_r, p4_Zr.
  exact (mod15 (Z.of_nat (S j)) _ _ t (Nat2Z.is_nonneg _) E HTlt).
Qed.
Lemma Q0pos : (0 <= Qh P d G0 0)%Z.
Proof. rewrite QhZ. apply Qz_pos; [apply (lZ ka Hk) | unfold W; lia | pose proof (G1 (i0 + 0)); lia]. Qed.
Lemma L_q : Z.to_N (Qh P d G0 0) mod p4 (S j) = T.
Proof.
  destruct win_ex as (_ & t' & _ & E).
  apply N2Z.inj. rewrite N2Z.inj_mod. rewrite (Z2N.id _ Q0pos). rewrite QhZ, Nat.add_0_r, p4_Zr.
  exact (mod15 (Z.of_nat (S j)) _ _ t' (Nat2Z.is_nonneg _) E HTlt).
Qed.
Lemma Pfacts : N.of_nat P = 23 * lK ka + 4 /\ 4 * N.of_nat ka <= lK ka + 3 /\ 21 <= lK ka /\ p4 j = 64 * uK ka /\ 3 * lK ka + 1 = uK ka.
Proof.
  split; [unfold P, P0K; lia|]. split; [apply (lK_lin ka Hk)|]. split; [apply (lK_ge ka Hk)|].
  split; [unfold j, uK; replace (ka + 3)%nat with (3 + ka)%nat by lia; rewrite p4_add; reflexivity|].
  apply lK_4. pose proof Hk. lia.
Qed.
Lemma hdiv : (15 * G0 + d) mod p4 (S j) = 0.
Proof.
  pose proof (Gz_divM l W (Ez i0) (Az i0) _ (HAz i0) HE0) as E2.
  apply N2Z.inj. rewrite N2Z.inj_mod, MZ, N2Z.inj_add, N2Z.inj_mul. change (Z.of_N 15) with 15%Z. change (Z.of_N 0) with 0%Z.
  change G0 with (gk d G0 0). rewrite GZ, Nat.add_0_r. unfold d. rewrite (dZ ka Hk). fold l W. rewrite E2.
  rewrite Z.mul_comm. apply Z.mod_mul. pose proof (lZ ka Hk) as Hl. fold l in Hl. lia.
Qed.
Theorem resB0_K : resB0 P j j d G0 nn (nn - 1) = true.
Proof.
  destruct Pfacts as (EP & Hlin & Hl21 & Ej & Eu).
  apply resB0_intro.
  - lia.
  - exact C0.
  - apply N2Z.inj_le. change G0 with (gk d G0 0). rewrite GZ. pose proof (G1 (i0 + 0)). lia.
  - exact hdiv.
  - apply gC. lia.
  - assert (H : Cn P < 2 * p4 (S P)).
    { apply N2Z.inj_lt. rewrite CnZ, N2Z.inj_mul, p4_Zr. unfold P. rewrite (WWZ ka Hk). fold l W. unfold Czz.
      pose proof (lZ ka Hk) as Hl. fold l in Hl. change (Z.of_N 2) with 2%Z. lia. }
    lia.
  - rewrite L_win. unfold T. rewrite Hj. apply pass_wY; [lia | rewrite <- Hj; unfold j; lia | rewrite <- Hj, Ej; lia].
  - lia.
  - exact Q0pos.
  - rewrite QhZ. unfold P. rewrite (WWZ ka Hk). fold l W.
    apply sz_q; [apply (lZ ka Hk) | apply HEz1 | apply HAz|].
    rewrite <- HEzS. apply szZ. lia.
  - rewrite L_q. unfold T. rewrite Hj. apply win_wY; try lia; rewrite <- ?Hj; try rewrite Ej; unfold j; (clear - EP Eu Hl21 Hlin P j ka;lia).
Qed.
Lemma VkF k : (k <= nn)%nat ->
  (Z.of_N (Vk P d G0 k) = 6 * (23 * l + 4) + 14 + 2 * Gz l W (Ez (i0 + k)) (Az (i0 + k)))%Z /\
  Vk P d G0 k mod 4 = 0 /\ Vk P d G0 k < 4 * p4 (S P).
Proof.
  intro Hkn. destruct (resB0_parts P j j d G0 nn (nn - 1) resB0_K) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & _).
  destruct (Vk_facts P j d G0 nn 0%Z HP HC HG0 Hdiv Hmax Hlt Hwin k Hkn) as (_ & F2 & F3 & F4 & _).
  split; [|split; assumption]. rewrite F2, GZ. unfold P. rewrite (V0_K ka Hk); rewrite (PZ ka) by exact Hk; reflexivity.
Qed.
Lemma exc3 a t cc m X : 1 <= cc -> X < p4 t -> (m + 1) * p4 t <= p4 a ->
  exc (p4 a * (cc * p4 t - 1) + m * p4 t + X) = (exc (cc - 1) + exc m + exc X)%Z.
Proof.
  intros Hc HX Hs. rewrite (N.mul_comm (p4 a)), <- N.add_assoc.
  rewrite exc_add by (clear - HX Hs; lia). rewrite (exc_add m X t HX).
  pose proof (p4_pos t) as HA.
  assert (Hc' : exists c', cc = c' + 1) by (exists (cc - 1); clear - Hc; lia). destruct Hc' as [c' Ec].
  replace (cc * p4 t - 1) with ((cc - 1) * p4 t + (p4 t - 1))
    by (rewrite Ec; replace (c' + 1 - 1) with c' by lia; clear - HA; lia).
  rewrite exc_add by (clear - HA; lia). rewrite exc_3s. lia.
Qed.
Lemma EzP i : Ez i = Z.of_N (p4 (2 * i)).
Proof. unfold Ez. rewrite pow16_4. reflexivity. Qed.
Lemma WwZ : Z.of_N (p4 (S (wK ka))) = (4 * W)%Z.
Proof. rewrite (W_w ka Hk). unfold W. lia. Qed.
Lemma cK1 : 1 <= cK ka.
Proof. unfold cK. lia. Qed.
Lemma cellV k X m : (k <= nn)%nat ->
  (6 * (23 * l + 4) + 14 + 2 * Gz l W (Ez (i0 + k)) (Az (i0 + k)) =
   4 * W * (cz l * Ez (i0 + k) - 1) + Z.of_N m * Ez (i0 + k) + Z.of_N X)%Z ->
  X < p4 (2 * (i0 + k)) -> (Z.of_N m + 1 <= 48 * (3 * l + 1) + 139 + 1)%Z ->
  Vk P d G0 k = p4 (S (wK ka)) * (cK ka * p4 (2 * (i0 + k)) - 1) + m * p4 (2 * (i0 + k)) + X /\
  (Z.of_N (sdV P (Vk P d G0 k)) = 3 * Z.of_nat (S P) + (exc (cK ka - 1) + exc m + exc X))%Z.
Proof.
  intros Hkn EV HX Hm. destruct (VkF k Hkn) as (F2 & F3 & F4).
  assert (H1 : 1 <= cK ka * p4 (2 * (i0 + k))).
  { pose proof cK1. pose proof (p4_pos (2 * (i0 + k))). change 1 with (1 * 1). apply N.mul_le_mono; assumption. }
  assert (EN : Vk P d G0 k = p4 (S (wK ka)) * (cK ka * p4 (2 * (i0 + k)) - 1) + m * p4 (2 * (i0 + k)) + X).
  { apply N2Z.inj. rewrite F2, EV. rewrite !N2Z.inj_add, !N2Z.inj_mul, WwZ, (N2Z.inj_sub _ _ H1), N2Z.inj_mul, (cZ ka Hk), <- EzP.
    reflexivity. }
  split; [exact EN|]. rewrite (sdV_exc P _ F3 F4). f_equal. rewrite EN. apply exc3; [apply cK1 | exact HX|].
  apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_add, WwZ, <- EzP. change (Z.of_N 1) with 1%Z.
  pose proof (sz_fam l W (Ez (i0 + k)) (lZ ka Hk) (HEz1 _) (szZ (i0 + k) ltac:(clear - Hkn i0;lia))) as S1.
  pose proof (HEz1 (i0 + k)) as S2.
  assert (S3 : ((Z.of_N m + 1) * Ez (i0 + k) <= (48 * (3 * l + 1) + 139 + 1) * Ez (i0 + k))%Z)
    by (apply Z.mul_le_mono_nonneg_r; (clear - Ez Hm S2 i0 l;lia)).
  clear - Ez G0 P S1 S3 W d i0 ka l;lia.
Qed.
Lemma exc_cK : exc (cK ka - 1) = (-2)%Z.
Proof. unfold cK, uK. replace (348 + 120 * p4 ka - 1) with (120 * p4 ka + 347) by lia. apply (exc_c1 ka Hk). Qed.
Definition X0P : N := if od then Xo n else Xe n.
Definition sK : N := 64 * lK ka + 27.
Definition m1K : N := 48 * uK ka + 139.
Let r := rK ka.
Lemma r_P : r = if od then 1%nat else 0%nat.
Proof. unfold r, rK, ka. rewrite odd_P. reflexivity. Qed.
Lemma ir_P : (i0 + r = n + 4)%nat.
Proof. rewrite r_P. unfold i0, ka. rewrite i0_P. apply ir_aux. Qed.
Lemma r_le : (r <= nn)%nat.
Proof. rewrite r_P. pose proof (if_le1 od). lia. Qed.
Lemma X0_eq : 5 * X0P + 5 * sK + 1 = p4 (2 * (n + 4)).
Proof. unfold X0P, sK, ka. rewrite lK_P, <- pow16_4. apply X0_aux. Qed.
Lemma m1Z : Z.of_N m1K = (48 * (3 * l + 1) + 139)%Z.
Proof. unfold m1K. rewrite N2Z.inj_add, N2Z.inj_mul, (uZ ka Hk). reflexivity. Qed.
Lemma sZ : Z.of_N sK = (64 * l + 27)%Z.
Proof. unfold sK, l. lia. Qed.
Lemma cell_r : Vk P d G0 r = p4 (S (wK ka)) * (cK ka * p4 (2 * (n + 4)) - 1) + m1K * p4 (2 * (n + 4)) + X0P /\
  (Z.of_N (sdV P (Vk P d G0 r)) = 3 * Z.of_nat (S P) + (-2 + 2 + (if od then - Z.of_nat n else - 2 - Z.of_nat n)))%Z.
Proof.
  pose proof r_le as Hr.
  pose proof X0_eq as EX. rewrite <- ir_P in EX.
  assert (EXZ : (5 * Z.of_N X0P + 5 * (64 * l + 27) + 1 = Ez (i0 + r))%Z) by (rewrite EzP, <- sZ; lia).
  destruct (cellV r X0P m1K Hr) as [E1 E2].
  - rewrite m1Z. apply V_form; [apply HAz | exact EXZ].
  - lia.
  - rewrite m1Z. lia.
  - rewrite ir_P in E1. split; [exact E1|].
    assert (Em : exc m1K = 2%Z) by (change m1K with (48 * p4 ka + 139); rewrite (exc_m1 ka 139 Hk ltac:(clear;lia)); reflexivity).
    rewrite E2, exc_cK, Em. unfold X0P. rewrite exc_X0. reflexivity.
Qed.
Lemma cell_0 : od = true ->
  (Z.of_N (sdV P (Vk P d G0 0)) = 3 * Z.of_nat (S P) + (- Z.of_nat n))%Z.
Proof.
  intro Hod.
  assert (Ei : i0 = (n + 3)%nat) by (unfold i0, ka; rewrite i0_P, Hod; reflexivity).
  assert (ET : 5 * To n + 5 * sK + 1 = 6 * p4 (2 * (i0 + 0))).
  { rewrite Nat.add_0_r, Ei. unfold sK, ka. rewrite lK_P, Hod, <- pow16_4.
    pose proof (Xr_eq 3544 21 4096 6 eq_refl n) as H. unfold To. rewrite H.
    rewrite Nat2N.inj_add, N.pow_add_r. change (16 ^ N.of_nat 3) with 4096. lia. }
  assert (ETZ : (5 * Z.of_N (To n) + 5 * (64 * l + 27) + 1 = 6 * Ez (i0 + 0))%Z) by (rewrite EzP, <- sZ; lia).
  pose proof HE0 as E0'. rewrite Hod in E0'. pose proof (lZ ka Hk) as Hl. fold l in Hl.
  destruct (cellV 0 (To n) (48 * uK ka + 138) ltac:(lia)) as [E1 E2].
  - replace (Z.of_N (48 * uK ka + 138)) with (48 * (3 * l + 1) + 138)%Z by (rewrite N2Z.inj_add, N2Z.inj_mul, (uZ ka Hk); reflexivity).
    apply V_formT; [apply HAz | exact ETZ].
  - apply N2Z.inj_lt. rewrite <- EzP. rewrite Nat.add_0_r in *. lia.
  - rewrite N2Z.inj_add, N2Z.inj_mul, (uZ ka Hk). fold l. lia.
  - rewrite E2, exc_cK. f_equal.
    assert (Em : exc (48 * uK ka + 138) = 3%Z) by (change (uK ka) with (p4 ka); rewrite (exc_m1 ka 138 Hk ltac:(clear;lia)); reflexivity).
    rewrite Em, exc_To. lia.
Qed.
Lemma regL_intro P' d' G0' n' kc cnt :
  (forall k, (k < cnt)%nat -> regG P' (Cn P') kc (gk d' G0' k) = true) -> regL P' d' G0' n' kc cnt = true.
Proof.
  intro H. unfold regL. cbv zeta. apply forallb_forall. intros k Hk. apply in_seq in Hk. rewrite gkL_nth by lia. apply H. lia.
Qed.
Lemma regL_K : regL P d G0 nn (kcK ka) (S r) = true.
Proof.
  apply regL_intro. intros k Hk. unfold regG.
  change (4 * p4 (S P) - 8 - 2 * (Cn P - gk d G0 k)) with (Vk P d G0 k).
  apply Z.eqb_eq. unfold ka at 1. rewrite kc_P. fold ka. fold P.
  destruct (Nat.eq_dec k r) as [->|Hne].
  - rewrite (proj2 cell_r). lia.
  - pose proof r_P as Er. pose proof (if_le1 od) as R1. rewrite <- Er in R1.
    assert (Er1 : r = 1%nat) by lia. assert (k = 0%nat) by lia. subst k.
    assert (Hod : od = true) by (apply if_1; rewrite <- Er; exact Er1).
    rewrite (cell_0 Hod).
    replace (if od then - Z.of_nat n else -2 - Z.of_nat n)%Z with (- Z.of_nat n)%Z by (rewrite Hod; reflexivity). lia.
Qed.
Lemma famB_K : famB P d G0 nn r (wK ka) (2 * (n + 4)) (cK ka * p4 (2 * (n + 4))) m1K X0P sK = true.
Proof.
  pose proof r_le as Hr.
  unfold famB.
  rewrite (proj2 (Nat.leb_le _ _) Hr).
  assert (H1 : 1 <= cK ka * p4 (2 * (n + 4))).
  { pose proof cK1. pose proof (p4_pos (2 * (n + 4))). change 1 with (1 * 1). apply N.mul_le_mono; assumption. }
  rewrite (proj2 (N.leb_le _ _) H1), (proj2 (N.eqb_eq _ _) X0_eq).
  change (4 * p4 (S P) - 8 - 2 * (Cn P - gk d G0 r)) with (Vk P d G0 r). rewrite N.mul_1_r.
  rewrite (proj2 (N.eqb_eq _ _) (proj1 cell_r)).
  assert (E2 : (2 * Z.of_N d - 15 * V0 P = 15 * 4 ^ Z.of_nat (S (wK ka)) + 15 * Z.of_N sK + 3)%Z).
  { unfold d. rewrite (dZ ka Hk). unfold P. rewrite (V0_K ka Hk); rewrite (PZ ka) by exact Hk; rewrite <- p4_Zr, WwZ, sZ. apply fam_E2. }
  rewrite (proj2 (Z.eqb_eq _ _) E2).
  assert (E3 : (m1K + 1) * p4 (2 * (n + 4) + 2 * (nn - r)) <= p4 (S (wK ka))).
  { replace (2 * (n + 4) + 2 * (nn - r))%nat with (2 * (i0 + nn))%nat by (pose proof ir_P; lia).
    apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_add, m1Z, WwZ, <- EzP. change (Z.of_N 1) with 1%Z.
    apply sz_fam; [apply (lZ ka Hk) | apply HEz1 | apply szZ; lia]. }
  rewrite (proj2 (N.leb_le _ _) E3). reflexivity.
Qed.
Theorem resB_P : resB P j j d G0 nn (nn - 1) (kcK ka) = true.
Proof.
  apply (resB1_ok _ _ _ _ _ _ _ _ r (wK ka) (2 * (n + 4))%nat (cK ka * p4 (2 * (n + 4))) m1K X0P sK).
  unfold resB1. rewrite resB0_K, regL_K, famB_K. reflexivity.
Qed.
End Main.
Theorem resB_K ka nn : (3 <= ka)%nat -> (1 <= nn)%nat -> (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat ->
  resB (P0K ka) (ka + 3) (ka + 3) (dK ka) (GK ka (i0K ka)) nn (nn - 1) (kcK ka) = true.
Proof.
  intros Hk Hnn Hsz. destruct (ka_cases ka Hk) as (od & n & ->). exact (resB_P od n nn Hnn Hsz).
Qed.
