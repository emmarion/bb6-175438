(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step
 e19_chain_to_chain e19_to_e21_chk e21_to_e36_cells e22_aend_to_aend e26_to_e485_digits e36_to_e78_old r13_to_s11_train s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e89_cert.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3r20_jumpc
 lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can lin3e19_cert.
Theorem e19_certS P0 c1 kp kc k0 j Wa rhoa na Wb rhob nb : (2 <= P0)%nat -> debB P0 = true ->
  lin3e16_turn.Chunk P0 kp kc Wa rhoa na -> lin3e16_turn.Chunk P0 kp kc Wb rhob nb ->
  (Z.of_nat rhob = 16 * Z.of_nat rhoa + c1)%Z ->
  (0 <= lin3e19_cycle.qY P0 c1 kp kc rhoa)%Z -> (lin3e19_cycle.qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat (S P0))%Z ->
  winB (S P0) k0 j (Z.to_N (lin3e19_cycle.qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  exists ct sf inc, lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some ((2 * P0 + 3)%nat, sf, 4%nat, inc, debc P0) /\
                    (sf <= 2 * LpN (2 * P0 + 3))%N /\
                    exists hf u, NF u /\ OSt (2 * P0 + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP0 Hdeb Ha Hb Erb Hq0 Hq5 HWn.
  assert (EY : (2 * (psi (FE (S P0) tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat (S P0) + 8)) =
                lin3e19_cycle.qY P0 c1 kp kc rhoa)%Z).
  { destruct Ha as (_ & _ & Ena & _). destruct Hb as (_ & _ & _ & Ekc).
    rewrite psiE_cells, Ekc, !nat_N_Z. unfold lin3e19_cycle.qY. lia. }
  destruct Hb as (_ & Hrb & _ & _).
  destruct (debB_spec P0 Hdeb) as (Yd & Ed & EYd).
  set (Yz := (psi (FE (S P0) tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat (S P0) + 8))%Z) in *.
  assert (Eq2 : (lin3e19_cycle.qY P0 c1 kp kc rhoa / 2 = Yz)%Z) by (rewrite <- EY, Z.mul_comm; apply Z.div_mul; lia).
  rewrite Eq2 in HWn.
  assert (HY0 : (0 <= Yz)%Z) by lia.
  apply (cert_numS P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) (debc P0) Yd (Z.to_N Yz) k0 j HP0); try assumption.
  - rewrite LpN_eq. clear - Hrb. lia.
  - clear. lia.
  - rewrite Z2N.id by exact HY0. reflexivity.
  - apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id, N2Z.inj_pow, nat_N_Z by exact HY0. change (Z.of_N 2) with 2%Z.
    change (Z.of_N 5) with 5%Z. change (Z.of_N 4) with 4%Z. clear - EY Hq5. lia.
Qed.
End lin3e89_cert.

Module lin3e89_dig.
Import lin3b1_jump lin3s7_blk lin3e19_can lin3e21_reg lin3e35_kap lin3e36_res.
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
  rewrite (exc_16 _ _ _ LL). rewrite He1, Hb. pose proof (div2_spec (ka + 9)). destruct (Nat.even ka); (clear - H Hk Hm;lia).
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
    by (do 8 (destruct ka as [|ka]; [(clear - Hk N3 N4 N5 N6 N7;lia)|]); reflexivity).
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
Import lin3e35_hcr lin3e36_ar lin3e36_resK.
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
  assert (Hm : ((ka + 9) / 2 <= m)%nat) by (unfold m, i; (clear - D9 Ha Hfit Hi0 Hk i;lia)).
  assert (Hnm : nK ka = (i + m)%nat) by (unfold m, i; lia).
  assert (Hi1 : (1 <= i)%nat) by (unfold i; lia).
  destruct (famA ka m Hk Hm) as (YA & EA & XA).
  set (o := Pat 1 i) in *. set (om := Pat 1 m) in *.
  pose proof (p16_Pat i) as EE. pose proof (p16_Pat m) as EM. fold o in EE. fold om in EM.
  pose proof (Pat_mul 13 m) as D13m. fold om in D13m. pose proof (Pat_mul 13 i) as D13i. fold o in D13i.
  pose proof (lK_4 ka ltac:(clear - Hk;lia)) as El.
  assert (EW : WK ka = p16 i * p16 m) by (rewrite (WK_nK ka ltac:(clear - Hk;lia)), Hnm, p16_add; reflexivity).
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
      + clear - EE EH El Hp i o;lia.
      + clear - D13m EB EH El i m o om;nia.
    - destruct (famB ka m Hk Hm) as (YB & EB & XB).
      destruct (famC ka i Hk ltac:(unfold i; lia)) as (H & EH & XH). fold o in EH.
      pose proof (Pat_lt 1 i ltac:(lia)) as Lo. fold o in Lo.
      exists YB, (256 * H + 189). split; [|split; [|split]].
      + replace (256 * H + 189) with (H * p16 2 + 189) by (change (p16 2) with 256; lia).
        rewrite exc_16 by (vm_compute; reflexivity). rewrite XB, XH. change (exc 189) with 0%Z. lia.
      + pose proof (Pat_lt 13 m ltac:(lia)). lia.
      + lia.
      + clear - A0 D13m EB EE EH El i m o om;nia. }
  destruct HBL as (YB & L4 & XBL & LB & LL & EBL).
  set (HL := 16 * Pat 13 (i - 1) + 9).
  assert (EHL : HL + 4 = 13 * o).
  { unfold HL. rewrite <- D13i. replace i with (S (i - 1)) at 2 by (clear - D2 EE EM EW HX Ha Hfit Hi0 Hk Hn1 Hnm i m o om;lia). cbn [Pat]. lia. }
  assert (XHL : exc HL = (1 - Z.of_nat i)%Z).
  { unfold HL. rewrite exc_16' by lia. rewrite (exc_Pat 13 (i - 1) ltac:(clear;lia) eq_refl). change (exc 9) with 0%Z. clear - D2 D9 Hfit Hi0 Hk Hm Hn1 Hnm i m;lia. }
  assert (LA : YA < p16 m) by (pose proof (Pat_lt 13 m ltac:(clear;lia)); (clear - D13m D9 EA EE EHL EM El HL Hk Hm i m o om;lia)).
  assert (LH : HL < p16 i) by (clear - EE EHL HL i o;lia).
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
    assert (ZA : Z.of_N YA = (13 * Z.of_N om - 40368 - 13920 * (3 * Z.of_N (lK ka) + 1))%Z) by (clear - D13m EA El m om;lia).
    assert (ZH : Z.of_N HL = (13 * Z.of_N o - 4)%Z) by (clear - EHL HL o;lia).
    assert (ZE : Z.of_N (p16 i) = (15 * Z.of_N o + 1)%Z) by (clear - EE i o;lia).
    assert (ZM : Z.of_N (p16 m) = (15 * Z.of_N om + 1)%Z) by (clear - EM m om;lia).
    rewrite EBL. rewrite ZA, ZH. rewrite ZE, ZM in HX |- *.
    change (Z.of_N 3) with 3%Z in HX. change (Z.of_N 1) with 1%Z.
    generalize dependent (Z.of_N X). generalize (Z.of_N o) (Z.of_N om) (Z.of_N (lK ka)). clear. intros zo zom zl x HX.
    match type of HX with (15 * x + ?R + 13 = ?T)%Z => assert (Ex : (15 * x = T - R - 13)%Z) by (clear - HX; lia) end.
    rewrite Ex. ring. }
  rewrite EX. unfold X'. rewrite (WK_nK ka ltac:(clear - Hk;lia)).
  assert (LW : YB * p16 i + L4 < p16 (nK ka)).
  { rewrite Hnm, p16_add.
    assert (T : YB * p16 i + p16 i <= p16 m * p16 i)
      by (replace (YB * p16 i + p16 i) with ((YB + 1) * p16 i) by ring; apply N.mul_le_mono_r; lia).
    lia. }
  rewrite (exc_16 _ _ _ LW).
  rewrite (exc_16 _ HL i LH), (exc_16 1 YA m LA), (exc_16 YB L4 i LL).
  change (exc 1) with (-1)%Z. rewrite XA, XHL. unfold eXK. clear - Hnm XBL i m;lia.
Qed.
End lin3e89_dig.

Module lin3e89_arr.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r20_round lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child
 lin3e19_land lin3e19_can lin3e21_res lin3e21_chk lin3e21_reg lin3e22_climb lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e36_ar lin3e36_res
 lin3e36_resK lin3e89_dig lin3e89_cert.
Local Open Scope Z_scope.
Definition gZ (ka a : nat) : Z := Z.of_N (GK ka (i0K ka + a)).
Definition dZK (ka : nat) : Z := Z.of_N (dK ka).
Definition pZ (ka : nat) : Z := Z.of_nat (P0K ka).
Definition wZ (ka : nat) : Z := Z.of_N (WK ka).
Definition fZ (ka : nat) : Z := 4 * (wZ ka * wZ ka).
Definition KzK (ka a : nat) : Z := 29 * gZ ka a + 2 * dZK ka - 3 * pZ ka - 11.
Lemma fZ_pow ka : (3 <= ka)%nat -> fZ ka = 4 ^ Z.of_nat (P0K ka + 2).
Proof.
  intro Hk. unfold fZ, wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk), p4_Zr.
  replace (P0K ka + 2)%nat with (S (PbK ka)) by (unfold PbK; lia). rewrite pow4_SZ. reflexivity.
Qed.
Lemma pair_facts ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in let kc := kcK ka in
  3 * Z.of_nat (rk P d G0 a) = 2 * gZ ka a + kc + 2 * pZ ka + 2 /\
  3 * Z.of_nat (rk P d G0 (S a)) = 2 * (16 * gZ ka a + dZK ka) + kc + 2 * pZ ka + 2 /\
  2 * Z.of_nat (nk P d G0 a) = 3 * Z.of_nat (rk P d G0 a) - kpZ P kc /\
  2 * Z.of_nat (nk P d G0 (S a)) = 3 * Z.of_nat (rk P d G0 (S a)) - kpZ P kc /\
  cE (S P) (N.of_nat (rk P d G0 (S a))) = kc /\
  30 * KzK ka a + 13 <= 28 * (wZ ka * wZ ka) /\
  exists ct sf inc hf u,
    lin3m3_child.childChk P (N.of_nat (rk P d G0 (S a))) (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) ct =
      Some ((2 * P + 3)%nat, sf, 4%nat, inc, 4%nat) /\ (sf <= 2 * LpN (2 * P + 3))%N /\
    NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros Hk Hfit Ha P d G0 kc.
  pose proof (resB_ok ka nn Hk Hfit) as HB. fold P d G0 kc in HB.
  destruct (resB_parts _ _ _ _ _ _ _ _ HB) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _ & Hq0 & Hq5 & HwB).
  assert (Ha1 : (a <= nn - 1)%nat) by (clear - G0 HP Ha Hk P d; lia).
  destruct (resB_e19 _ _ _ _ _ _ _ _ HB a Ha1) as (C1 & C2 & Eo & Q0 & Q5 & HWn & _).
  pose proof (res_rho P _ d G0 nn kc HP HC HG0 Hdiv Hmax Hlt Hwin a ltac:(lia) (regB_Reg _ _ _ _ _ _ _ _ HB a ltac:((clear - Ha1; lia)))) as R1.
  pose proof (res_rho P _ d G0 nn kc HP HC HG0 Hdiv Hmax Hlt Hwin (S a) ltac:(lia) (regB_Reg _ _ _ _ _ _ _ _ HB (S a) ltac:((clear - Ha1; lia)))) as R2.
  pose proof (V0_K ka Hk) as EV. fold P in EV. rewrite EV in R1, R2.
  assert (Eg : forall k, gk d G0 k = GK ka (i0K ka + k)) by (intro k; unfold d, G0, G0K; apply (gk_GK ka Hk)).
  assert (EgS : Z.of_N (gk d G0 (S a)) = 16 * gZ ka a + dZK ka).
  { cbn [gk]. rewrite N2Z.inj_add, N2Z.inj_mul, Eg. reflexivity. }
  rewrite EgS in R2. rewrite Eg in R1. fold (gZ ka a) in R1. change (pZ ka) with (Z.of_nat P).
  split; [(clear - G0 HP Hdiv Hk P R1 d kc; lia)|]. split; [(clear - G0 HP Hk P R2 d kc; lia)|].
  destruct C1 as (_ & _ & En1 & _). destruct C2 as (X1 & X2 & En2 & Ec2).
  split; [exact En1|]. split; [exact En2|]. split; [exact Ec2|].
  split.
  -
    pose proof (Qh_mono P _ d G0 nn kc HP HC HG0 Hdiv Hmax Hlt Hwin (S a) (nn - 1) ltac:((clear - G0 HG0 HP Ha Hdiv Hk P d; lia))) as QM.
    unfold Qh in QM, Hq5. rewrite EgS in QM.
    pose proof (CzZ ka Hk) as ECz. fold P in ECz. rewrite ECz in QM, Hq5. unfold Czz in *.
    pose proof (WWZ ka Hk) as EWW. fold P in EWW. rewrite EWW in QM, Hq5.
    pose proof (dZ ka Hk) as Ed. unfold dz in Ed. fold d in Ed.
    pose proof (lZ ka Hk) as Hl. pose proof (WuZ ka Hk) as HWu.
    unfold KzK, pZ, dZK, wZ. change (P0K ka) with P. change (dK ka) with d.
    assert (EPz : Z.of_nat P = 23 * Z.of_N (lK ka) + 4) by (unfold P, P0K; (clear; lia)).
    assert (HW : 16 * (3 * Z.of_N (lK ka) + 1) <= Z.of_N (WK ka)).
    { pose proof (W_sz ka Hk 0 ltac:(destruct Hfit as [_ F]; unfold i0K in F; (clear - Ed F G0 HG0 HP HWu Ha Hdiv Hk Hl P d; lia))) as S0.
      change (16 ^ N.of_nat 0)%N with 1%N in S0. pose proof (uZ ka Hk) as Eu. (clear - Ed Eu G0 HG0 HP Hdiv Hk Hl P S0 d; lia). }
    set (w := Z.of_N (WK ka)) in *. set (l := Z.of_N (lK ka)) in *. set (g := gZ ka a) in *.
    set (gm := Z.of_N (gk d G0 (nn - 1))) in *.
    assert (Hg0 : 0 <= g) by (unfold g, gZ; (clear; lia)).
    assert (Hw2 : 1000 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; (first [clear - Ed EgS G0 HG0 HP HW Hdiv Hk Hl Hq5 P QM d g gm l w; lia | clear - Ed EgS G0 HP HW Hdiv Hk Hl Hq5 P QM d g gm l w; lia | clear - Ed G0 HG0 HP HW Hdiv Hk Hl P d l w; lia | lia])).
    change (dZK ka) with (Z.of_N d) in QM. clear - QM Hq5 Ed Hl HW Hg0 Hw2 EPz. lia.
  - assert (HP2 : (2 <= P)%nat) by (pose proof (P0_ge ka Hk); unfold P; (clear - H; lia)).
    destruct (e19_certS P (c1Z P d kc) (kpZ P kc) kc _ _ _ _ _ _ _ _ HP2 (debB_K ka Hk)
                (conj (proj1 (proj1 (resB_e19 _ _ _ _ _ _ _ _ HB a Ha1))) (proj2 (proj1 (resB_e19 _ _ _ _ _ _ _ _ HB a Ha1))))
                (conj X1 (conj X2 (conj En2 Ec2))) Eo Q0 Q5 HWn) as (ct & sf & inc & Hc & Hsf & hf & u & Hu & HO).
    pose proof (debc_K ka Hk) as Edb. fold P in Edb. rewrite Edb in Hc. exists ct, sf, inc, hf, u. split; [exact Hc|]. split; [exact Hsf|]. split; [exact Hu | exact HO].
Qed.
Definition sA45 (ka a : nat) : Z := 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) + 75 * pZ ka + 8 + 15 * eXK ka.
Definition nA3 (ka a : nat) : Z := 57 * gZ ka a + 3 * dZK ka + 2 * fZ ka + 21 * pZ ka + 103 - 3 * eXK ka.
Definition qK (ka : nat) : nat := N.to_nat (46 * LpN (ka - 2) + 11).
Lemma P_qK ka : (3 <= ka)%nat -> P0K ka = (2 * qK ka + 5)%nat.
Proof. intro Hk. unfold P0K, qK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia. Qed.
Lemma nq_P ka : (3 <= ka)%nat -> 2 * Z.of_nat (nK ka) + Z.of_nat (qK ka) = pZ ka - 2.
Proof. intro Hk. unfold pZ. rewrite (P_qK ka Hk). unfold nK, qK. lia. Qed.
Lemma fZ_ge ka : (3 <= ka)%nat -> 16 <= fZ ka.
Proof.
  intro Hk. rewrite (fZ_pow ka Hk), Nat2Z.inj_add, Z.pow_add_r by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)). change (4 ^ Z.of_nat 2) with 16. lia.
Qed.
Lemma W2_q ka : (3 <= ka)%nat -> wZ ka * wZ ka = 4096 * (15 * Z.of_N (Pat 1 (qK ka)) + 1).
Proof.
  intro Hk. unfold wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk). unfold PbK. rewrite (P_qK ka Hk).
  replace (S (2 * qK ka + 5)) with (6 + 2 * qK ka)%nat by lia. rewrite p4_add, <- pow16_4, p16_Pat. change (p4 6) with 4096%N. lia.
Qed.
Lemma ar_hv F K g dd p kc rka rkS nka psiO tw hv :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> K = 29 * g + 2 * dd - 3 * p - 11 ->
  15 * psiO = 22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (3 * rkS - kc - (3 * rka + nka + 2)) - 15 * (4 - 4) ->
  psiO = tw - 4 * 1 + hv - (4 * (2 * p + 3) + 9) ->
  15 * (tw + hv) = 22 * (F * F) - 30 * (F * K) - 112.
Proof.
  intros R1 R2 N1 EK V1 Hpsi.
  assert (E : 3 * rkS - kc - (3 * rka + nka + 2) = K - 4 * p - 12) by lia.
  rewrite E in V1. subst psiO. clear - V1.
  replace (22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (K - 4 * p - 12) - 15 * (4 - 4))
    with (22 * (F * F) - 30 * (F * K) - 120 * p - 487) in V1 by ring. lia.
Qed.
Lemma ar_psi F K g dd p kc rka rkS nka psiO :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> K = 29 * g + 2 * dd - 3 * p - 11 ->
  15 * psiO = 22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (3 * rkS - kc - (3 * rka + nka + 2)) - 15 * (4 - 4) ->
  15 * psiO = 22 * (F * F) - 30 * (F * K) - 120 * p - 487.
Proof.
  intros R1 R2 N1 EK V1.
  assert (E : 3 * rkS - kc - (3 * rka + nka + 2) = K - 4 * p - 12) by lia.
  rewrite E in V1. rewrite V1. ring.
Qed.
Lemma ar_h0 F K tw ww : 30 * K + 13 <= 28 * ww -> F = 4 * ww -> 16 <= F -> tw + 4 <= F * F ->
  15 * (tw + 0) = 22 * (F * F) - 30 * (F * K) - 112 -> False.
Proof.
  intros HB EF HF TB E.
  assert (HFK : F * (30 * K + 13) <= F * (7 * F)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (F * (30 * K + 13)) with (30 * (F * K) + 13 * F) in HFK by ring. replace (F * (7 * F)) with (7 * (F * F)) in HFK by ring.
  lia.
Qed.
Lemma ar_fin F K g dd p kc rka rkS nka nkS psiO tw sf sdu inc cO eX :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> 2 * nkS = 3 * rkS - (3 * kc - 12 * (p + 1) - 28) ->
  15 * (tw + F * F) = 22 * (F * F) - 30 * (F * K) - 112 ->
  psiO = tw - 4 * 1 + F * F - (4 * (2 * p + 3) + 9) -> psiO = 3 * sf - cO ->
  3 * sf = tw + sdu + F * F + 12 -> sdu = 3 * (2 * p - 2) + (eX - (p - 2)) ->
  3 * (inc + cO) = 3 * kc + 3 * (3 * rka + nka + 2) + 2 * F + 12 * p + 43 + 3 * 4 ->
  45 * sf = 22 * (F * F) - 30 * (F * K) + 75 * p + 8 + 15 * eX /\
  3 * (inc + 3 + nkS) = 57 * g + 3 * dd + 2 * F + 21 * p + 103 - 3 * eX.
Proof. intros. split; lia. Qed.
Theorem arr_cert ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  exists ct sf inc,
    lin3m3_child.childChk P (N.of_nat (rk P d G0 (S a))) (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) ct =
      Some ((2 * P + 3)%nat, sf, 4%nat, inc, 4%nat) /\ (sf <= 2 * LpN (2 * P + 3))%N /\
    45 * Z.of_N sf = sA45 ka a /\
    3 * (Z.of_N inc + 3 + Z.of_nat (nk P d G0 (S a))) = nA3 ka a /\
    15 * psi (FO (2 * P + 3) tE) sf = 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) - 120 * pZ ka - 487.
Proof.
  intros Hk Hfit Ha P d G0.
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & R2 & N1 & N2 & Ec & HB & ct & sf & inc & hf & u & Hc & Hsf & Hu & HO).
  fold P d G0 in R1, R2, N1, N2, Ec, Hc, Hsf, HO.
  exists ct, sf, inc. split; [exact Hc|]. split; [exact Hsf|].
  destruct (child_value _ _ _ _ _ _ _ _ _ Hc Hsf) as (_ & V1 & V2).
  destruct (OSt_facts _ _ _ _ HO) as (_ & _ & _ & _ & _ & _ & Hpsi).
  destruct HO as (Hh & Hok & Hfz & Hlen & _ & _ & Es).
  rewrite psiE_cells, Ec in V1. rewrite Ec in V2.
  pose proof (psiO_cells (2 * P + 3) sf) as EcO.
  set (w := u ++ [pC; pA; pC; pA; pDp]) in *.
  assert (Enf : nfrz w = 1%N) by (unfold w; rewrite nfrz_app, (nfrz_NF u Hu); reflexivity).
  assert (ETv : Tv w = (1024 * Tv u + 1904)%N) by (unfold w; rewrite Tv_app; reflexivity).
  assert (EsD : sD w = (sD u + 10)%N) by (unfold w; rewrite sD_app; reflexivity).
  assert (Elu : length u = (2 * P - 2)%nat) by (unfold w in Hlen; rewrite length_app in Hlen; cbn [length] in Hlen; clear - Hlen; lia).
  pose proof (T_rel w) as TR. pose proof (Tv_bnd w) as TB. rewrite Hlen in TB.
  pose proof (fZ_pow ka Hk) as EF. fold P in EF. unfold FF in V1, V2. rewrite <- EF in V1, V2.
  assert (EFF : Z.of_N (4 ^ N.of_nat (S (2 * P + 3))) = fZ ka * fZ ka).
  { rewrite EF, <- Z.pow_add_r by (clear; lia). rewrite p4_Zr. f_equal. clear. lia. }
  pose proof (LpN_q (2 * P + 3)) as ELq.
  rewrite Enf in Hpsi. unfold hvO in Hpsi. unfold offO, lin3r20_jumpc.offR in Es. cbn [isOdd levF] in Es.
  set (kc := kcK ka) in *. unfold kpZ in N1, N2.
  assert (EgbZ : Z.of_N (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) =
                 3 * Z.of_nat (rk P d G0 a) + Z.of_nat (nk P d G0 a) + 2) by (clear; lia).
  rewrite EgbZ in V1, V2. rewrite nat_N_Z in V1.
  assert (EP' : Z.of_nat (2 * P + 3) = 2 * pZ ka + 3) by (unfold pZ; fold P; clear; lia).
  assert (EPz : Z.of_nat P = pZ ka) by reflexivity.
  assert (EPS : Z.of_nat (S P) = pZ ka + 1) by (unfold pZ; fold P; clear; lia).
  assert (EP2 : Z.of_nat (2 * P - 2) = 2 * pZ ka - 2) by (unfold pZ; fold P; pose proof (P_qK ka Hk) as EE; fold P in EE; clear - EE; lia).
  rewrite EPS in N1, N2. rewrite EPz in V1. rewrite EP' in Hpsi. rewrite EPz in V2.
  change (Z.of_nat 4) with 4 in V1, V2. change (Z.of_N 1) with 1 in Hpsi.
  set (F := fZ ka) in *. set (K := KzK ka a) in *.
  assert (EK : K = 29 * gZ ka a + 2 * dZK ka - 3 * pZ ka - 11) by reflexivity.
  pose proof (ar_hv _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 N1 EK V1 Hpsi) as Ehv.
  pose proof (ar_psi _ _ _ _ _ _ _ _ _ _ R1 R2 N1 EK V1) as Epsi.
  assert (Eh0 : hf = 0%N).
  { destruct Hh as [E0|E1]; [exact E0|exfalso]. rewrite E1 in Ehv. change ((1 - 1) * _)%N with 0%N in Ehv. change (Z.of_N 0) with 0 in Ehv.
    assert (T2 : Z.of_N (Tv w) + 4 <= F * F) by (rewrite <- EFF; clear - TB; lia).
    exact (ar_h0 F K _ (wZ ka * wZ ka) HB eq_refl (fZ_ge ka Hk) T2 Ehv). }
  rewrite Eh0 in Ehv, Es, Hpsi. change (0 =? 1)%N with false in Es. cbv iota in Es.
  change (1 - 0)%N with 1%N in Ehv, Hpsi. rewrite N.mul_1_l, EFF in Ehv, Hpsi.
  set (q := qK ka). set (oq := Z.of_N (Pat 1 q)).
  pose proof (W2_q ka Hk) as EW2. fold q oq in EW2.
  assert (EFq : F = 16384 * (15 * oq + 1)) by (unfold F, fZ; rewrite EW2; ring).
  set (Xz := 28 * (4096 * oq + 273) + 1 - 2 * K).
  assert (E15X : 15 * Xz + 30 * K + 13 = 28 * (wZ ka * wZ ka)) by (unfold Xz; rewrite EW2; ring).
  assert (HX0 : 0 <= Xz) by (clear - E15X HB; lia).
  pose proof (excX ka nn a (Z.to_N Xz) Hk Hfit Ha) as EX. rewrite Z2N.id in EX by exact HX0.
  specialize (EX E15X). set (X := Z.to_N Xz) in *.
  assert (ETu : Tv u = (((X * 4 ^ N.of_nat 1 + 3) * 16 ^ N.of_nat q + Pat 7 q) * 4 ^ N.of_nat 1 + 0)%N).
  { apply N2Z.inj. apply (Z.mul_reg_l _ _ 15360 ltac:(clear; lia)).
    rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul.
    rewrite p16_Pat, (Pat_mul 7 q). rewrite !N2Z.inj_add, !N2Z.inj_mul. fold oq.
    unfold X. rewrite Z2N.id by exact HX0. change (Z.of_N (4 ^ N.of_nat 1)) with 4.
    change (Z.of_N 0) with 0. change (Z.of_N 3) with 3. change (Z.of_N 7) with 7. change (Z.of_N 15) with 15. change (Z.of_N 1) with 1.
    assert (E1 : 15360 * Z.of_N (Tv u) = 7 * (F * F) - 30 * (F * K) - 28672) by (clear - Ehv ETv; lia).
    rewrite E1, EFq. unfold Xz. ring. }
  assert (Exu : exc (Tv u) = eXK ka - 2 * Z.of_nat (nK ka) - Z.of_nat q).
  { rewrite ETu. rewrite exc_add by (vm_compute; reflexivity).
    rewrite exc_16 by (apply Pat_lt; clear; lia). rewrite exc_add by (vm_compute; reflexivity).
    rewrite EX, (exc_Pat 7 q ltac:(clear; lia) eq_refl). change (exc 3) with 0. change (exc 0) with 0. ring. }
  assert (EsDu : Z.of_N (sD u) = 3 * Z.of_nat (2 * P - 2) + exc (Tv u)).
  { pose proof (lowW_eq (2 * P - 2) [] u Hu Elu) as EL. cbn [app] in EL.
    assert (P2 : (2 * P - 2 = S (2 * P - 3))%nat) by (pose proof (P_qK ka Hk) as EE; fold P in EE; clear - EE; lia).
    rewrite <- EL at 1. rewrite P2, lin3s11_train.sD_lowW.
    pose proof (sdV_exc (2 * P - 3) (Tv u) (Tv_mod4 u)) as SE. unfold sdV in SE.
    rewrite lin3s11_train.sumLo_eq, N.add_0_l in SE. apply SE.
    pose proof (Tv_bnd u) as TBu. rewrite Elu, P2 in TBu.
    rewrite (Nat2N.inj_succ (S (2 * P - 3))), N.pow_succ_r' in TBu. clear - TBu. lia. }
  pose proof (nq_P ka Hk) as Enq. fold q in Enq.
  assert (E3s : 3 * Z.of_N sf = Z.of_N (Tv w) + Z.of_N (sD u) + F * F + 12) by (clear - Es TR EsD ELq EFF; lia).
  assert (Esdu : Z.of_N (sD u) = 3 * (2 * pZ ka - 2) + (eXK ka - (pZ ka - 2))) by (clear - EsDu Exu Enq EP2; lia).
  rewrite EcO in Hpsi.
  unfold sA45, nA3. fold F K.
  assert (Fin := ar_fin F K _ _ _ kc _ _ _ _ _ _ _ _ _ (cO (2 * P + 3) sf) _ R1 R2 N1 N2 Ehv Hpsi eq_refl E3s Esdu V2).
  destruct Fin as [F1 F2]. split; [exact F1|]. split; [exact F2 | exact Epsi].
Qed.
Lemma chunk_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  cE (S P) (N.of_nat (rk P d G0 a)) = kcK ka /\ (rk P d G0 a < Lp (S P))%nat.
Proof.
  intros Hk Hfit Ha P d G0.
  pose proof (resB_ok ka nn Hk Hfit) as HB. fold P d G0 in HB.
  destruct (resB_e19 _ _ _ _ _ _ _ _ HB a ltac:(lia)) as ((_ & Hr & _ & Ec) & _). split; [exact Ec | exact Hr].
Qed.
End lin3e89_arr.
