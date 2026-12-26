From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e19_can lin3e21_reg lin3e35_kap lin3e36_res.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation p16 k := (16 ^ N.of_nat k).
Lemma p16_S k : p16 (S k) = 16 * p16 k.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.
Lemma p16_pos k : 1 <= p16 k.
Proof. pose proof (N.pow_nonzero 16 (N.of_nat k) ltac:(lia)). lia. Qed.
Lemma p16_add a b : p16 (a + b) = p16 a * p16 b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma p4_SS k : p4 (S (S k)) = 16 * p4 k.
Proof. rewrite !Nat2N.inj_succ, !N.pow_succ_r'. lia. Qed.
Lemma exc_16 A B k : B < p16 k -> exc (A * p16 k + B) = (exc A + exc B)%Z.
Proof. intro H. rewrite pow16_4 in *. apply exc_add. exact H. Qed.
Lemma exc_16' A B : B < 16 -> exc (16 * A + B) = (exc A + exc B)%Z.
Proof. intro H. pose proof (exc_16 A B 1 H) as E. change (p16 1) with 16 in E. rewrite <- E. f_equal. lia. Qed.
Lemma div2_spec a : (2 * (a / 2) <= a < 2 * (a / 2) + 2)%nat.
Proof. pose proof (Nat.div_mod_eq a 2). pose proof (Nat.mod_upper_bound a 2). lia. Qed.
Fixpoint Pat (d : N) (k : nat) : N := match k with O => 0 | S k' => 16 * Pat d k' + d end.
Lemma Pat_eq d k : 15 * Pat d k + d = d * p16 k.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [Pat]. rewrite p16_S. lia. Qed.
Lemma Pat_lt d k : d < 16 -> Pat d k < p16 k.
Proof. intro H. pose proof (Pat_eq d k). pose proof (p16_pos k). nia. Qed.
Lemma Pat_app d a b : Pat d (a + b) = Pat d a * p16 b + Pat d b.
Proof.
  induction b as [|b IH]; [rewrite Nat.add_0_r; cbn; lia|].
  rewrite Nat.add_succ_r. cbn [Pat]. rewrite IH, p16_S. lia.
Qed.
Lemma exc_Pat d k : d < 16 -> exc d = (-1)%Z -> exc (Pat d k) = (- Z.of_nat k)%Z.
Proof.
  intros Hd He. induction k as [|k IH]; [reflexivity|]. cbn [Pat]. rewrite (exc_16' _ _ Hd), IH, He. lia.
Qed.
Definition GI (A : N) (k m : nat) (e : Z) : Prop := exists Y, Y + A * p4 k = Pat 13 m /\ exc Y = e.
Lemma GI_step A k m e : GI A k m e -> GI A (S (S k)) (S m) (e - 1)%Z.
Proof.
  intros (Y & E & He). exists (16 * Y + 13). split; [cbn [Pat]; rewrite p4_SS; lia|].
  rewrite exc_16' by lia. rewrite He. reflexivity.
Qed.
Lemma GI_ext A k m e j : GI A k m e -> GI A k (j + m) (e - Z.of_nat j)%Z.
Proof.
  intros (Y & E & He). pose proof (Pat_app 13 j m) as EP. pose proof (Pat_lt 13 m ltac:(lia)) as L.
  exists (Pat 13 j * p16 m + Y). split; [lia|]. rewrite exc_16 by lia. rewrite (exc_Pat 13 j ltac:(lia) eq_refl), He. lia.
Qed.
Lemma GI_steps A r m0 e j : GI A r m0 e -> GI A (r + 2 * j) (m0 + j) (e - Z.of_nat j)%Z.
Proof.
  intro H. induction j as [|j IH].
  - replace (r + 2 * 0)%nat with r by lia. replace (m0 + 0)%nat with m0 by lia. replace (e - Z.of_nat 0)%Z with e by lia. exact H.
  - replace (r + 2 * S j)%nat with (S (S (r + 2 * j))) by lia. replace (m0 + S j)%nat with (S (m0 + j)) by lia.
    replace (e - Z.of_nat (S j))%Z with (e - Z.of_nat j - 1)%Z by lia. apply GI_step. exact IH.
Qed.
Lemma GI_all A e0 e1 : GI A 0 4 e0 -> GI A 1 5 e1 -> forall k m, ((k + 9) / 2 <= m)%nat ->
  GI A k m ((if Nat.even k then e0 + 4 else e1 + 5) - Z.of_nat m)%Z.
Proof.
  intros H0 H1 k m Hm. destruct (Nat.even k) eqn:Ev.
  - apply Nat.even_spec in Ev. destruct Ev as [j ->].
    assert (Hj : (4 + j <= m)%nat) by (pose proof (div2_spec (2 * j + 9)); lia).
    pose proof (GI_ext A _ _ _ (m - (4 + j)) (GI_steps A 0 4 e0 j H0)) as G.
    replace (m - (4 + j) + (4 + j))%nat with m in G by lia. replace (0 + 2 * j)%nat with (2 * j)%nat in G by lia.
    replace (e0 - Z.of_nat j - Z.of_nat (m - (4 + j)))%Z with (e0 + 4 - Z.of_nat m)%Z in G by lia. exact G.
  - assert (Od : Nat.odd k = true) by (rewrite <- Nat.negb_even, Ev; reflexivity).
    apply Nat.odd_spec in Od. destruct Od as [j ->].
    assert (Hj : (5 + j <= m)%nat) by (pose proof (div2_spec (2 * j + 1 + 9)); lia).
    pose proof (GI_ext A _ _ _ (m - (5 + j)) (GI_steps A 1 5 e1 j H1)) as G.
    replace (m - (5 + j) + (5 + j))%nat with m in G by lia. replace (1 + 2 * j)%nat with (2 * j + 1)%nat in G by lia.
    replace (e1 - Z.of_nat j - Z.of_nat (m - (5 + j)))%Z with (e1 + 5 - Z.of_nat m)%Z in G by lia. exact G.
Qed.
Definition FI (B A : N) (ka m : nat) (e : Z) : Prop := exists Y, Y + B + A * p4 ka = Pat 13 m /\ exc Y = e.
Lemma FI_ext B A ka m e j : FI B A ka m e -> FI B A ka (j + m) (e - Z.of_nat j)%Z.
Proof.
  intros (Y & E & He). pose proof (Pat_app 13 j m) as EP. pose proof (Pat_lt 13 m ltac:(lia)) as L.
  exists (Pat 13 j * p16 m + Y). split; [lia|]. rewrite exc_16 by lia. rewrite (exc_Pat 13 j ltac:(lia) eq_refl), He. lia.
Qed.
Lemma FI_from B A ka m0 e m : FI B A ka m0 e -> (m0 <= m)%nat -> FI B A ka m (e + Z.of_nat m0 - Z.of_nat m)%Z.
Proof.
  intros H Hm. pose proof (FI_ext B A ka m0 e (m - m0) H) as G. replace (m - m0 + m0)%nat with m in G by lia.
  replace (e - Z.of_nat (m - m0))%Z with (e + Z.of_nat m0 - Z.of_nat m)%Z in G by lia. exact G.
Qed.
Lemma FI_big B A e0 e1 b ka m : GI A 0 4 e0 -> GI A 1 5 e1 -> (exists Y0, Y0 + B = Pat 13 4 /\ exc Y0 = b) ->
  (8 <= ka)%nat -> ((ka + 9) / 2 <= m)%nat ->
  FI B A ka m ((if Nat.even ka then e0 + 4 else e1 + 5) + b + 4 - Z.of_nat m)%Z.
Proof.
  intros H0 H1 (Y0 & E0 & Hb) Hk Hm.
  destruct (GI_all A e0 e1 H0 H1 (ka - 8) (m - 4) ltac:(pose proof (div2_spec (ka - 8 + 9)); pose proof (div2_spec (ka + 9)); lia)) as (Y1 & E1 & He1).
  assert (Ev : Nat.even (ka - 8) = Nat.even ka).
  { replace ka with ((ka - 8) + 2 * 4)%nat at 2 by lia. rewrite Nat.even_add_mul_2. reflexivity. }
  rewrite Ev in He1.
  pose proof (Pat_app 13 (m - 4) 4) as EP. replace (m - 4 + 4)%nat with m in EP by (pose proof (div2_spec (ka + 9)); lia).
  pose proof (Pat_lt 13 4 ltac:(lia)) as L.
  assert (E4 : p4 ka = p4 (ka - 8) * p16 4).
  { rewrite pow16_4, <- p4_add. f_equal. lia. }
  exists (Y1 * p16 4 + Y0). split; [rewrite E4, EP, <- E1, <- E0; ring|].
  assert (LL : Y0 < p16 4) by (clear - L E0; lia).
  rewrite (exc_16 _ _ _ LL). rewrite He1, Hb. pose proof (div2_spec (ka + 9)). destruct (Nat.even ka); lia.
Qed.
Definition eAK (ka : nat) : Z :=
  match ka with 3%nat | 4%nat => 9 | 5%nat | 6%nat => 6 | 7%nat => 3 | _ => if Nat.even ka then 6 else 3 end.
Definition eBK (ka : nat) : Z := match ka with 3%nat | 4%nat => 4 | _ => 7 end.
Ltac fi_base := match goal with |- FI ?B ?A ?ka ?m _ => exists (Pat 13 m - B - A * p4 ka); split; vm_compute; reflexivity end.
Ltac gi_base := match goal with |- GI ?A ?k ?m _ => exists (Pat 13 m - A * p4 k); split; vm_compute; reflexivity end.
Ltac y0_base := match goal with |- exists Y0, Y0 + ?B = _ /\ _ => exists (Pat 13 4 - B); split; vm_compute; reflexivity end.
Theorem famA ka m : (3 <= ka)%nat -> ((ka + 9) / 2 <= m)%nat -> FI 40368 13920 ka m (eAK ka - Z.of_nat m)%Z.
Proof.
  intros Hk Hm.
  destruct (Nat.eq_dec ka 3) as [->|N3]. { apply (FI_from _ _ _ 6 3%Z); [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 4) as [->|N4]. { apply (FI_from _ _ _ 6 3%Z); [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 5) as [->|N5]. { apply (FI_from _ _ _ 7 (-1)%Z); [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 6) as [->|N6]. { apply (FI_from _ _ _ 7 (-1)%Z); [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 7) as [->|N7]. { apply (FI_from _ _ _ 8 (-5)%Z); [fi_base | exact Hm]. }
  assert (G0 : GI 13920 0 4 (-1)%Z) by gi_base. assert (G1 : GI 13920 1 5 (-5)%Z) by gi_base.
  assert (B0 : exists Y0, Y0 + 40368 = Pat 13 4 /\ exc Y0 = (-1)%Z) by y0_base.
  pose proof (FI_big 40368 13920 _ _ _ ka m G0 G1 B0 ltac:(lia) Hm) as F.
  replace (eAK ka) with (if Nat.even ka then 6 else 3)%Z
    by (do 8 (destruct ka as [|ka]; [lia|]); reflexivity).
  destruct (Nat.even ka); exact F.
Qed.
Lemma famB_gen B b : (B = 4036 /\ b = 0%Z) \/ (B = 4037 /\ b = 1%Z) -> forall ka m,
  (3 <= ka)%nat -> ((ka + 9) / 2 <= m)%nat -> FI B 1392 ka m (eBK ka + b - Z.of_nat m)%Z.
Proof.
  intros HB ka m Hk Hm.
  destruct (Nat.eq_dec ka 3) as [->|N3].
  { destruct HB as [[-> ->]|[-> ->]]; [apply (FI_from _ _ _ 6 (-2)%Z) | apply (FI_from _ _ _ 6 (-1)%Z)]; first [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 4) as [->|N4].
  { destruct HB as [[-> ->]|[-> ->]]; [apply (FI_from _ _ _ 6 (-2)%Z) | apply (FI_from _ _ _ 6 (-1)%Z)]; first [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 5) as [->|N5].
  { destruct HB as [[-> ->]|[-> ->]]; [apply (FI_from _ _ _ 7 0%Z) | apply (FI_from _ _ _ 7 1%Z)]; first [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 6) as [->|N6].
  { destruct HB as [[-> ->]|[-> ->]]; [apply (FI_from _ _ _ 7 0%Z) | apply (FI_from _ _ _ 7 1%Z)]; first [fi_base | exact Hm]. }
  destruct (Nat.eq_dec ka 7) as [->|N7].
  { destruct HB as [[-> ->]|[-> ->]]; [apply (FI_from _ _ _ 8 (-1)%Z) | apply (FI_from _ _ _ 8 0%Z)]; first [fi_base | exact Hm]. }
  assert (G0 : GI 1392 0 4 (-1)%Z) by gi_base. assert (G1 : GI 1392 1 5 (-2)%Z) by gi_base.
  assert (B0 : exists Y0, Y0 + B = Pat 13 4 /\ exc Y0 = b) by (destruct HB as [[-> ->]|[-> ->]]; y0_base).
  pose proof (FI_big B 1392 _ _ _ ka m G0 G1 B0 ltac:(lia) Hm) as F.
  replace (eBK ka) with 7%Z by (do 8 (destruct ka as [|ka]; [lia|]); reflexivity).
  destruct (Nat.even ka); cbn in F; replace (7 + b - Z.of_nat m)%Z with (3 + b + 4 - Z.of_nat m)%Z by lia; exact F.
Qed.
Definition famB := famB_gen 4036 0%Z (or_introl (conj eq_refl eq_refl)).
Definition famB1 := famB_gen 4037 1%Z (or_intror (conj eq_refl eq_refl)).
Lemma lK_SS ka : (1 <= ka)%nat -> lK (S (S ka)) = 16 * lK ka + 5.
Proof. intro H. unfold lK. replace (S (S ka) - 1)%nat with (S (S (ka - 1))) by lia. rewrite !LpN_S. lia. Qed.
Lemma i0K_SS ka : i0K (S (S ka)) = S (i0K ka).
Proof. unfold i0K. replace (S (S ka)) with (ka + 1 * 2)%nat by lia. rewrite Nat.div_add by lia. lia. Qed.
Definition CI (T : N) (ka i : nat) (e : Z) : Prop := exists H, T + Pat 1 i = 256 * H + 209 + 64 * lK ka /\ exc H = e.
Lemma CI_step T ka i e : (1 <= ka)%nat -> CI T ka i e -> CI (16 * T) (S (S ka)) (S i) (e + 1)%Z.
Proof.
  intros Hk (H & E & He). exists (16 * H + 11). split; [cbn [Pat]; rewrite (lK_SS ka Hk); lia|].
  rewrite exc_16' by lia. rewrite He. reflexivity.
Qed.
Lemma CI_ext ka i e : (2 <= i)%nat -> CI 0 ka i e -> CI 0 ka (S i) (e - 1)%Z.
Proof.
  intros Hi (H & E & He). pose proof (Pat_app 1 1 i) as EP. change (Pat 1 1) with 1 in EP. cbn [Nat.add] in EP.
  pose proof (Pat_lt 1 i ltac:(lia)) as L.
  assert (E2 : p16 i = 256 * p16 (i - 2)).
  { replace i with (2 + (i - 2))%nat at 1 by lia. rewrite p16_add. reflexivity. }
  exists (1 * p16 (i - 2) + H). split; [lia|]. rewrite exc_16 by lia. rewrite He. change (exc 1) with (-1)%Z. lia.
Qed.
Lemma CI_exts ka i e j : (2 <= i)%nat -> CI 0 ka i e -> CI 0 ka (i + j) (e - Z.of_nat j)%Z.
Proof.
  intros Hi H. induction j as [|j IH].
  - replace (i + 0)%nat with i by lia. replace (e - Z.of_nat 0)%Z with e by lia. exact H.
  - replace (i + S j)%nat with (S (i + j)) by lia. replace (e - Z.of_nat (S j))%Z with (e - Z.of_nat j - 1)%Z by lia.
    apply CI_ext; [lia | exact IH].
Qed.
Lemma CI_diag r i0 e j : (1 <= r)%nat -> CI 0 r i0 e -> CI 0 (r + 2 * j) (i0 + j) (e + Z.of_nat j)%Z.
Proof.
  intros Hr H. induction j as [|j IH].
  - replace (r + 2 * 0)%nat with r by lia. replace (i0 + 0)%nat with i0 by lia. replace (e + Z.of_nat 0)%Z with e by lia. exact H.
  - replace (r + 2 * S j)%nat with (S (S (r + 2 * j))) by lia. replace (i0 + S j)%nat with (S (i0 + j)) by lia.
    replace (e + Z.of_nat (S j))%Z with (e + Z.of_nat j + 1)%Z by lia.
    change 0 with (16 * 0). apply CI_step; [lia | exact IH].
Qed.
Theorem famC ka i : (3 <= ka)%nat -> (ka / 2 + 3 <= i)%nat -> CI 0 ka i (Z.of_nat ka + 2 - Z.of_nat i)%Z.
Proof.
  intros Hk Hi. pose proof (div2_spec ka) as D.
  assert (B3 : CI 0 3 4 1%Z) by (exists ((Pat 1 4 - 209 - 64 * lK 3) / 256); split; vm_compute; reflexivity).
  assert (B4 : CI 0 4 5 1%Z) by (exists ((Pat 1 5 - 209 - 64 * lK 4) / 256); split; vm_compute; reflexivity).
  destruct (Nat.even ka) eqn:Ev.
  - apply Nat.even_spec in Ev. destruct Ev as [j Ej].
    pose proof (CI_exts _ (5 + (j - 2)) _ (i - (5 + (j - 2))) ltac:(lia) (CI_diag 4 5 1%Z (j - 2) ltac:(lia) B4)) as G.
    replace (4 + 2 * (j - 2))%nat with ka in G by lia. replace (5 + (j - 2) + (i - (5 + (j - 2))))%nat with i in G by lia.
    replace (1 + Z.of_nat (j - 2) - Z.of_nat (i - (5 + (j - 2))))%Z with (Z.of_nat ka + 2 - Z.of_nat i)%Z in G by lia. exact G.
  - assert (Od : Nat.odd ka = true) by (rewrite <- Nat.negb_even, Ev; reflexivity).
    apply Nat.odd_spec in Od. destruct Od as [j Ej].
    pose proof (CI_exts _ (4 + (j - 1)) _ (i - (4 + (j - 1))) ltac:(lia) (CI_diag 3 4 1%Z (j - 1) ltac:(lia) B3)) as G.
    replace (3 + 2 * (j - 1))%nat with ka in G by lia. replace (4 + (j - 1) + (i - (4 + (j - 1))))%nat with i in G by lia.
    replace (1 + Z.of_nat (j - 1) - Z.of_nat (i - (4 + (j - 1))))%Z with (Z.of_nat ka + 2 - Z.of_nat i)%Z in G by lia. exact G.
Qed.
Lemma CI0_diag r e j : (1 <= r)%nat -> CI (p16 (i0K r)) r (i0K r) e ->
  CI (p16 (i0K (r + 2 * j))) (r + 2 * j) (i0K (r + 2 * j)) (e + Z.of_nat j)%Z.
Proof.
  intros Hr H. induction j as [|j IH].
  - replace (r + 2 * 0)%nat with r by lia. replace (e + Z.of_nat 0)%Z with e by lia. exact H.
  - replace (r + 2 * S j)%nat with (S (S (r + 2 * j))) by lia. rewrite i0K_SS, p16_S.
    replace (e + Z.of_nat (S j))%Z with (e + Z.of_nat j + 1)%Z by lia. apply CI_step; [lia | exact IH].
Qed.
Theorem famC0 ka : (3 <= ka)%nat -> CI (p16 (i0K ka)) ka (i0K ka) (Z.of_nat ka + 1 - Z.of_nat (i0K ka))%Z.
Proof.
  intros Hk. pose proof (div2_spec ka) as D.
  assert (B3 : CI (p16 (i0K 3)) 3 (i0K 3) 1%Z) by (exists ((4096 + Pat 1 3 - 209 - 64 * lK 3) / 256); split; vm_compute; reflexivity).
  assert (B4 : CI (p16 (i0K 4)) 4 (i0K 4) 1%Z) by (exists ((65536 + Pat 1 4 - 209 - 64 * lK 4) / 256); split; vm_compute; reflexivity).
  destruct (Nat.even ka) eqn:Ev.
  - apply Nat.even_spec in Ev. destruct Ev as [j Ej].
    pose proof (CI0_diag 4 1%Z (j - 2) ltac:(lia) B4) as G. replace (4 + 2 * (j - 2))%nat with ka in G by lia.
    replace (1 + Z.of_nat (j - 2))%Z with (Z.of_nat ka + 1 - Z.of_nat (i0K ka))%Z in G by (unfold i0K; lia). exact G.
  - assert (Od : Nat.odd ka = true) by (rewrite <- Nat.negb_even, Ev; reflexivity).
    apply Nat.odd_spec in Od. destruct Od as [j Ej].
    pose proof (CI0_diag 3 1%Z (j - 1) ltac:(lia) B3) as G. replace (3 + 2 * (j - 1))%nat with ka in G by lia.
    replace (1 + Z.of_nat (j - 1))%Z with (Z.of_nat ka + 1 - Z.of_nat (i0K ka))%Z in G by (unfold i0K; lia). exact G.
Qed.
From L3 Require Import lin3e35_hcr lin3e36_ar lin3e36_resK.
Lemma Pat_mul d k : Pat d k = d * Pat 1 k.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [Pat]. rewrite IH. lia. Qed.
Lemma Ai_Pat i : Ai i = 3 * Pat 1 i.
Proof. induction i as [|i IH]; [reflexivity|]. cbn [Ai Pat]. rewrite IH. lia. Qed.
Lemma p16_Pat k : p16 k = 15 * Pat 1 k + 1.
Proof. pose proof (Pat_eq 1 k). lia. Qed.
Definition nK (ka : nat) : nat := N.to_nat (23 * LpN (ka - 2) + 7).
Lemma Pb_nK ka : (2 <= ka)%nat -> PbK ka = (4 * nK ka)%nat.
Proof.
  intro H. unfold PbK, P0K, nK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia.
Qed.
Lemma WK_nK ka : (2 <= ka)%nat -> WK ka = p16 (nK ka).
Proof.
  intro H. rewrite (Pb_nK ka H). replace 16 with (2 ^ 4) by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia.
Qed.
Lemma p16_i0 ka : p16 (i0K ka) <= 256 * p4 ka.
Proof.
  unfold i0K. rewrite p16_add. change (p16 2) with 256. rewrite pow16_4.
  pose proof (div2_spec ka) as D. assert (D' : (2 * (ka / 2) <= ka)%nat) by lia.
  assert (M : p4 (2 * (ka / 2)) <= p4 ka) by (apply N.pow_le_mono_r; lia). lia.
Qed.
Definition eXK (ka : nat) : Z := Z.of_nat ka + 2 + eAK ka + eBK ka.
Theorem excX ka nn a X : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  (15 * Z.of_N X + 30 * (29 * Z.of_N (GK ka (i0K ka + a)) + 2 * Z.of_N (dK ka) - 3 * Z.of_nat (P0K ka) - 11) + 13 =
   28 * (Z.of_N (WK ka) * Z.of_N (WK ka)))%Z ->
  exc X = (eXK ka - 2 * Z.of_nat (nK ka))%Z.
Proof.
  intros Hk [Hn1 Hfit] Ha HX.
  rewrite (Pb_nK ka ltac:(lia)) in Hfit.
  set (i := (i0K ka + a)%nat) in *. set (m := (nK ka - i)%nat).
  pose proof (div2_spec ka) as D2. pose proof (div2_spec (ka + 9)) as D9.
  assert (Hi0 : i0K ka = (ka / 2 + 2)%nat) by reflexivity.
  assert (Hm : ((ka + 9) / 2 <= m)%nat) by (unfold m, i; lia).
  assert (Hnm : nK ka = (i + m)%nat) by (unfold m, i; lia).
  assert (Hi1 : (1 <= i)%nat) by (unfold i; lia).
  destruct (famA ka m Hk Hm) as (YA & EA & XA).
  set (o := Pat 1 i) in *. set (om := Pat 1 m) in *.
  pose proof (p16_Pat i) as EE. pose proof (p16_Pat m) as EM. fold o in EE. fold om in EM.
  pose proof (Pat_mul 13 m) as D13m. fold om in D13m. pose proof (Pat_mul 13 i) as D13i. fold o in D13i.
  pose proof (lK_4 ka ltac:(lia)) as El.
  assert (EW : WK ka = p16 i * p16 m) by (rewrite (WK_nK ka ltac:(lia)), Hnm, p16_add; reflexivity).
  assert (HBL : exists YB L4, (exc YB + exc L4 = eBK ka + Z.of_nat ka + 2 - Z.of_nat m - Z.of_nat i)%Z /\
                 YB < p16 m /\ L4 < p16 i /\
                 (Z.of_N (p16 i) * Z.of_N YB + Z.of_N L4 =
                  Z.of_N (p16 i) * (13 * Z.of_N om - 4036 - 1392 * (3 * Z.of_N (lK ka) + 1)) + Z.of_N o - 20 - 64 * Z.of_N (lK ka))%Z).
  { destruct (Nat.eq_dec a 0) as [A0|A0].
    - destruct (famB1 ka m Hk Hm) as (YB & EB & XB).
      assert (Ei : i = i0K ka) by (unfold i; lia).
      pose proof (famC0 ka Hk) as (H & EH & XH). rewrite <- Ei in EH, XH. fold o in EH.
      pose proof (p16_i0 ka) as Hp. rewrite <- Ei in Hp.
      exists YB, (256 * H + 189). split; [|split; [|split]].
      + replace (256 * H + 189) with (H * p16 2 + 189) by (change (p16 2) with 256; lia).
        rewrite exc_16 by (vm_compute; reflexivity). rewrite XB, XH. change (exc 189) with 0%Z. lia.
      + pose proof (Pat_lt 13 m ltac:(lia)). lia.
      + lia.
      + nia.
    - destruct (famB ka m Hk Hm) as (YB & EB & XB).
      destruct (famC ka i Hk ltac:(unfold i; lia)) as (H & EH & XH). fold o in EH.
      pose proof (Pat_lt 1 i ltac:(lia)) as Lo. fold o in Lo.
      exists YB, (256 * H + 189). split; [|split; [|split]].
      + replace (256 * H + 189) with (H * p16 2 + 189) by (change (p16 2) with 256; lia).
        rewrite exc_16 by (vm_compute; reflexivity). rewrite XB, XH. change (exc 189) with 0%Z. lia.
      + pose proof (Pat_lt 13 m ltac:(lia)). lia.
      + lia.
      + nia. }
  destruct HBL as (YB & L4 & XBL & LB & LL & EBL).
  set (HL := 16 * Pat 13 (i - 1) + 9).
  assert (EHL : HL + 4 = 13 * o).
  { unfold HL. rewrite <- D13i. replace i with (S (i - 1)) at 2 by lia. cbn [Pat]. lia. }
  assert (XHL : exc HL = (1 - Z.of_nat i)%Z).
  { unfold HL. rewrite exc_16' by lia. rewrite (exc_Pat 13 (i - 1) ltac:(lia) eq_refl). change (exc 9) with 0%Z. lia. }
  assert (LA : YA < p16 m) by (pose proof (Pat_lt 13 m ltac:(lia)); lia).
  assert (LH : HL < p16 i) by lia.
  set (X' := ((1 * p16 m + YA) * p16 i + HL) * WK ka + (YB * p16 i + L4)).
  assert (EX : X = X').
  { apply N2Z.inj. apply (Z.mul_reg_l _ _ 15 ltac:(lia)).
    rewrite (GKZ ka Hk), (dZ ka Hk) in HX. fold i in HX. rewrite Ai_Pat in HX. fold o in HX.
    unfold Gz, dz, cz in HX.
    assert (ZP : Z.of_nat (P0K ka) = (23 * Z.of_N (lK ka) + 4)%Z) by (unfold P0K; lia).
    rewrite ZP in HX.
    unfold X'. rewrite EW in HX |- *.
    repeat (first [rewrite N2Z.inj_add in HX | rewrite N2Z.inj_mul in HX]). repeat (first [rewrite N2Z.inj_add | rewrite N2Z.inj_mul]).
    replace (Z.of_N YB * Z.of_N (p16 i))%Z with (Z.of_N (p16 i) * Z.of_N YB)%Z by ring.
    assert (ZA : Z.of_N YA = (13 * Z.of_N om - 40368 - 13920 * (3 * Z.of_N (lK ka) + 1))%Z) by lia.
    assert (ZH : Z.of_N HL = (13 * Z.of_N o - 4)%Z) by lia.
    assert (ZE : Z.of_N (p16 i) = (15 * Z.of_N o + 1)%Z) by lia.
    assert (ZM : Z.of_N (p16 m) = (15 * Z.of_N om + 1)%Z) by lia.
    rewrite EBL. rewrite ZA, ZH. rewrite ZE, ZM in HX |- *.
    change (Z.of_N 3) with 3%Z in HX. change (Z.of_N 1) with 1%Z.
    generalize dependent (Z.of_N X). generalize (Z.of_N o) (Z.of_N om) (Z.of_N (lK ka)). clear. intros zo zom zl x HX.
    match type of HX with (15 * x + ?R + 13 = ?T)%Z => assert (Ex : (15 * x = T - R - 13)%Z) by (clear - HX; lia) end.
    rewrite Ex. ring. }
  rewrite EX. unfold X'. rewrite (WK_nK ka ltac:(lia)).
  assert (LW : YB * p16 i + L4 < p16 (nK ka)).
  { rewrite Hnm, p16_add.
    assert (T : YB * p16 i + p16 i <= p16 m * p16 i)
      by (replace (YB * p16 i + p16 i) with ((YB + 1) * p16 i) by ring; apply N.mul_le_mono_r; lia).
    lia. }
  rewrite (exc_16 _ _ _ LW).
  rewrite (exc_16 _ HL i LH), (exc_16 1 YA m LA), (exc_16 YB L4 i LL).
  change (exc 1) with (-1)%Z. rewrite XA, XHL. unfold eXK. lia.
Qed.
