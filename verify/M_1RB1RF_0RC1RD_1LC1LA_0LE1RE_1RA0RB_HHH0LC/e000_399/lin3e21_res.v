From BusyCoq Require TM.
From L3 Require lin3e16_turn lin3e19_cycle.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3r13_psi lin3e16_child lin3e16_res lin3s7_blk lin3e19_land lin3e19_can lin3e19_cert lin3e21_pass.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition Cz (P : nat) : Z := (3 * Z.of_N (s0N P) - cO P (s0N P) + 4 * Z.of_nat P + 9)%Z.
Definition Cn (P : nat) : N := Z.to_N (Cz P).
Section Res.
Variables (P j : nat) (d G0 : N) (n : nat) (kc : Z).
Fixpoint gk (k : nat) : N := match k with O => G0 | S k' => 16 * gk k' + d end.
Definition Yk (k : nat) : N := Cn P - gk k.
Let M : N := p4 (S j).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HC : (0 <= Cz P)%Z.
Hypothesis HG0 : 1 <= G0.
Hypothesis Hdiv : (15 * G0 + d) mod M = 0.
Hypothesis Hmax : gk n <= Cn P.
Hypothesis Hlt : Cn P - G0 < 2 * p4 (S P).
Hypothesis Hwin : passB P j ((Cn P - G0) mod M) = true.
Set Default Proof Using "All".
Lemma gk_S k : gk k <= gk (S k).
Proof. cbn [gk]. lia. Qed.
Lemma gk_le k k' : (k <= k')%nat -> gk k <= gk k'.
Proof. induction 1 as [|k' _ IH]; [lia|]. pose proof (gk_S k'). lia. Qed.
Lemma gk_mod k : exists t u, gk k = G0 + t * M /\ 15 * gk k + d = u * M.
Proof.
  induction k as [|k (t & u & E1 & E2)].
  - pose proof (proj1 (N.Lcm0.mod_divide _ _) Hdiv) as [u Eu]. exists 0, u. cbn [gk]. split; [lia|exact Eu].
  - exists (t + u), (16 * u). cbn [gk]. split; nia.
Qed.
Lemma sub_mod (x t : N) : t * M <= x -> (x - t * M) mod M = x mod M.
Proof.
  intro H. rewrite <- (N.Div0.mod_add (x - t * M) t M). f_equal. lia.
Qed.
Lemma Yk_mod k : (k <= n)%nat -> Yk k mod M = (Cn P - G0) mod M.
Proof.
  intro Hk. destruct (gk_mod k) as (t & _ & E & _). pose proof (gk_le k n Hk) as Hle.
  unfold Yk. rewrite E. replace (Cn P - (G0 + t * M)) with (Cn P - G0 - t * M) by lia.
  apply sub_mod. lia.
Qed.
Lemma Yk_Z k : (k <= n)%nat ->
  (Z.of_N (Yk k) = psi (FO P tE) (s0N P) - Z.of_N (gk k) + (4 * Z.of_nat P + 9))%Z.
Proof.
  intro Hk. pose proof (gk_le k n Hk) as Hle. unfold Yk. rewrite N2Z.inj_sub by lia.
  unfold Cn. rewrite Z2N.id by exact HC. unfold Cz. rewrite psiO_cells. lia.
Qed.
Definition hk (k : nat) : nat := N.to_nat (hOf P (Yk k)).
Definition wk (k : nat) : list ps := lowW (Yk k) P.
Definition Wk (k : nat) : list ps := chW (hk k) (wk k).
Definition Bk (k : nat) : list ps := chB (hk k) (wk k).
Definition rk (k : nat) : nat := N.to_nat (valW (Bk k)).
Definition nk (k : nat) : nat := (3 + (3 * N.to_nat (s0N P - (valW (wk k) + offO P (hOf P (Yk k)))) + 2))%nat.
Theorem res_pass k : (k <= n)%nat ->
  PassOK P (N.to_nat (gk k)) (nk k) (Wk k) /\
  rnd (Wk k) = (blk (S P) (rk k), false, true) /\ (rk k < Lp (S P))%nat /\
  Tv (Bk k) + 2 * Yk k + 8 = 4 * p4 (S P) /\
  cE (S P) (N.of_nat (rk k)) = (Z.of_N (sD (Bk k)) + 4 * Z.of_nat P + 12)%Z /\
  (3 * Z.of_nat (rk k) = Z.of_N (Tv (Bk k)) + Z.of_N (sD (Bk k)))%Z.
Proof.
  intro Hk. pose proof (gk_le 0 k ltac:(lia)) as Hge. cbn [gk] in Hge. pose proof (gk_le k n Hk) as Hle.
  assert (HY : Yk k < 2 * p4 (S P)) by (unfold Yk; lia).
  assert (HWk : passB P j (Yk k mod p4 (S j)) = true) by (fold M; rewrite (Yk_mod k Hk); exact Hwin).
  destruct (pass_win P j (gk k) (Yk k) HP ltac:(lia) (Yk_Z k Hk) HY HWk) as (_ & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  fold (hk k) in H1, H2, H3, H4, H5, H6, H7. fold (wk k) in H1, H2, H3, H4, H5, H6, H7.
  fold (Wk k) in H1, H2. fold (Bk k) in H2, H3, H4, H5, H6, H7. fold (rk k) in H4, H5.
  split; [exact H1|]. split; [rewrite H2, H4 at 1; reflexivity|]. split; [exact H5|]. split; [exact H3|].
  unfold rk. rewrite N2Nat.id. split; [exact H6|]. rewrite N_nat_Z. exact H7.
Qed.
Theorem res_loop c l0 R :
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P c (map (fun k => N.to_nat (gk k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk k, Wk k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  intro Hd.
  pose proof (e16_loop P c HP Hd (map (fun k => (N.to_nat (gk k), (nk k, Wk k))) (rev (seq 0 (S n)))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (k & <- & Hk). apply in_rev, in_seq in Hk.
  cbn [fst snd]. exact (proj1 (res_pass k ltac:(lia))).
Qed.
Definition Reg (k : nat) : Prop := (Z.of_N (sD (Bk k)) + 4 * Z.of_nat P + 12 = kc)%Z.
Definition kpZ : Z := (3 * kc - 12 * Z.of_nat (S P) - 28)%Z.
Definition V0 : Z := (4 * 4 ^ Z.of_nat (S P) - 8 - 2 * Cz P)%Z.
Definition c1Z : Z := ((2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12)) / 3)%Z.
Theorem res_chunk k : (k <= n)%nat -> Reg k -> lin3e16_turn.Chunk P kpZ kc (Wk k) (rk k) (nk k).
Proof.
  intros Hk HR. destruct (res_pass k Hk) as (H1 & H2 & H3 & _ & H5 & _).
  apply (PassOK_Chunk P _ _ _ _ kc H1 H2 H3). rewrite H5. exact HR.
Qed.
Lemma p4_Z a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem res_rho k : (k <= n)%nat -> Reg k ->
  (3 * Z.of_nat (rk k) = 2 * Z.of_N (gk k) + V0 + kc - 4 * Z.of_nat P - 12)%Z.
Proof.
  intros Hk HR. destruct (res_pass k Hk) as (_ & _ & _ & H4 & _ & H6).
  pose proof (gk_le k n Hk) as Hle.
  assert (EY : (Z.of_N (Yk k) = Cz P - Z.of_N (gk k))%Z).
  { unfold Yk. rewrite N2Z.inj_sub by lia. unfold Cn. rewrite Z2N.id by exact HC. reflexivity. }
  apply (f_equal Z.of_N) in H4. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Z in H4.
  change (Z.of_N 2) with 2%Z in H4. change (Z.of_N 8) with 8%Z in H4. change (Z.of_N 4) with 4%Z in H4.
  unfold Reg in HR. unfold V0. clear - H4 H6 EY HR. lia.
Qed.
Theorem res_orbit k : (S k <= n)%nat -> Reg k -> Reg (S k) ->
  (Z.of_nat (rk (S k)) = 16 * Z.of_nat (rk k) + c1Z)%Z /\
  (3 * c1Z = 2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12))%Z.
Proof.
  intros Hk R1 R2. pose proof (res_rho k ltac:(lia) R1) as E1. pose proof (res_rho (S k) Hk R2) as E2.
  cbn [gk] in E2. rewrite N2Z.inj_add, N2Z.inj_mul in E2. change (Z.of_N 16) with 16%Z in E2.
  set (x := (Z.of_nat (rk (S k)) - 16 * Z.of_nat (rk k))%Z).
  assert (E : (2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12) = x * 3)%Z) by (unfold x; clear - E1 E2; lia).
  assert (Ec : c1Z = x) by (unfold c1Z; rewrite E; apply Z.div_mul; lia).
  rewrite Ec. split; [unfold x; lia | clear - E; lia].
Qed.
Definition Qh (a : nat) : Z := (29 * Z.of_N (gk a) + 2 * Z.of_N d + Cz P - 2 * 4 ^ Z.of_nat (S P))%Z.
Theorem res_qY a : (S a <= n)%nat -> Reg a -> Reg (S a) -> lin3e19_cycle.qY P c1Z kpZ kc (rk a) = (2 * Qh a)%Z.
Proof.
  intros Ha R1 R2. destruct (res_orbit a Ha R1 R2) as [_ Ec]. pose proof (res_rho a ltac:(lia) R1) as E1.
  unfold lin3e19_cycle.qY, Qh, kpZ. unfold V0 in *. rewrite Nat2Z.inj_succ. clear - Ec E1. lia.
Qed.
Lemma Qh_mono a b : (a <= b)%nat -> (Qh a <= Qh b)%Z.
Proof. intro H. pose proof (gk_le a b H). unfold Qh. lia. Qed.
Lemma Qh_mod a : (0 <= Qh 0)%Z -> Z.to_N (Qh a) mod M = Z.to_N (Qh 0) mod M.
Proof.
  intro H0. destruct (gk_mod a) as (t & _ & E & _).
  assert (EQ : Z.to_N (Qh a) = Z.to_N (Qh 0) + (29 * t) * M).
  { apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, !Z2N.id; [| exact H0 | pose proof (Qh_mono 0 a ltac:(lia)); lia].
    unfold Qh. rewrite E. cbn [gk]. rewrite N2Z.inj_add, !N2Z.inj_mul. lia. }
  rewrite EQ. apply N.Div0.mod_add.
Qed.
Section Stack.
Variables (k0 m : nat).
Hypothesis Hm : (S m <= n)%nat.
Hypothesis HReg : forall k, (k <= S m)%nat -> Reg k.
Hypothesis Hq0 : (0 <= Qh 0)%Z.
Hypothesis Hq5 : (2 * Qh m <= 5 * 4 ^ Z.of_nat (S P))%Z.
Hypothesis HwinB : winB (S P) k0 j (Z.to_N (Qh 0) mod M) = true.
Theorem res_e19 a : (a <= m)%nat ->
  lin3e16_turn.Chunk P kpZ kc (Wk a) (rk a) (nk a) /\
  lin3e16_turn.Chunk P kpZ kc (Wk (S a)) (rk (S a)) (nk (S a)) /\
  (Z.of_nat (rk (S a)) = 16 * Z.of_nat (rk a) + c1Z)%Z /\
  (0 <= lin3e19_cycle.qY P c1Z kpZ kc (rk a))%Z /\
  (lin3e19_cycle.qY P c1Z kpZ kc (rk a) <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (lin3e19_cycle.qY P c1Z kpZ kc (rk a) / 2) mod 4 ^ N.of_nat (S j)) = true /\
  ((2 <= a)%nat -> Z.of_nat (rk a) = 256 * Z.of_nat (rk (a - 2)) + 17 * c1Z)%Z /\
  ((4 <= a)%nat -> Z.of_nat (rk (a - 2)) = 256 * Z.of_nat (rk (a - 4)) + 17 * c1Z)%Z.
Proof.
  intro Ha.
  assert (Hr : forall k, (k <= S m)%nat -> Reg k) by exact HReg.
  split; [apply res_chunk; [lia | apply Hr; lia]|].
  split; [apply res_chunk; [lia | apply Hr; lia]|].
  destruct (res_orbit a ltac:(lia) (Hr a ltac:(lia)) (Hr (S a) ltac:(lia))) as [Eo _].
  split; [exact Eo|].
  rewrite (res_qY a ltac:(lia) (Hr a ltac:(lia)) (Hr (S a) ltac:(lia))).
  pose proof (Qh_mono 0 a ltac:(lia)) as M1. pose proof (Qh_mono a m Ha) as M2.
  split; [lia|]. split; [lia|].
  split.
  { rewrite Z.mul_comm, Z.div_mul by lia. fold M. rewrite (Qh_mod a Hq0). exact HwinB. }
  assert (two : forall b, (2 <= b)%nat -> (b <= S m)%nat -> Z.of_nat (rk b) = (256 * Z.of_nat (rk (b - 2)) + 17 * c1Z)%Z).
  { intros b Hb Hbm.
    destruct (res_orbit (b - 2) ltac:(lia) (Hr (b - 2)%nat ltac:(lia)) (Hr (S (b - 2)) ltac:(lia))) as [E1 _].
    destruct (res_orbit (b - 1) ltac:(lia) (Hr (b - 1)%nat ltac:(lia)) (Hr (S (b - 1)) ltac:(lia))) as [E2 _].
    replace (S (b - 2)) with (b - 1)%nat in E1 by lia. replace (S (b - 1)) with b in E2 by lia. lia. }
  split.
  - intro H2. apply two; lia.
  - intro H4. replace (a - 4)%nat with (a - 2 - 2)%nat by lia. apply two; lia.
Qed.
End Stack.
End Res.
Unset Default Proof Using.
