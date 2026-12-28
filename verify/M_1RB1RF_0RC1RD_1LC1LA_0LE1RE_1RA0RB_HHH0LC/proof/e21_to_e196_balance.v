(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e17_to_e54_endl
 e19_to_e29_pass e22_aend_to_aend e22_to_e57_ev e35_to_e702_origin e9_to_e16_pi r_to_t_count.
From L3 Require lin3e36_ar lin3e36_deb.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e21_reg.
Import lin3s7_blk lin3e0_fastphi lin3e19_can lin3e21_pass lin3e21_res lin3e21_chk.
Local Open Scope N_scope.
Lemma p4_Zr a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Definition ed (d : N) : Z := if d =? 1 then (-1)%Z else if d =? 2 then 1%Z else 0%Z.
Fixpoint excL (l : list N) : Z := match l with [] => 0%Z | d :: l' => (ed d + excL l')%Z end.
Definition exc (V : N) : Z := excL (digN V).
Definition D4 (l : list N) : Prop := Forall (fun d => d < 4) l.
Lemma excL_zero l : D4 l -> val4 l = 0 -> excL l = 0%Z.
Proof.
  induction 1 as [|d l Hd _ IH]; intro E; [reflexivity|]. cbn [val4] in E. cbn [excL].
  assert (d = 0) by lia. subst d. rewrite IH by lia. reflexivity.
Qed.
Lemma excL_val l1 : forall l2, D4 l1 -> D4 l2 -> val4 l1 = val4 l2 -> excL l1 = excL l2.
Proof.
  induction l1 as [|d1 l1 IH]; intros l2 H1 H2 E.
  - cbn [val4] in E. symmetry. cbn [excL]. apply excL_zero; [exact H2 | lia].
  - destruct l2 as [|d2 l2].
    + apply excL_zero; [exact H1 | exact E].
    + inversion H1 as [|? ? Hd1 Hl1]; inversion H2 as [|? ? Hd2 Hl2]; subst. cbn [val4] in E. cbn [excL].
      assert (d1 = d2) by lia. subst. f_equal. apply IH; try assumption. lia.
Qed.
Lemma excL_app l1 l2 : excL (l1 ++ l2) = (excL l1 + excL l2)%Z.
Proof. induction l1 as [|d l1 IH]; [reflexivity|]. cbn [app excL]. rewrite IH. lia. Qed.
Lemma val4_app l1 l2 : val4 (l1 ++ l2) = val4 l1 + p4 (length l1) * val4 l2.
Proof.
  induction l1 as [|d l1 IH]; [cbn [app val4 length]; change (p4 0) with 1; lia|].
  cbn [app val4 length]. rewrite IH, pow4_S. lia.
Qed.
Fixpoint digT (t : nat) (B : N) : list N := match t with O => [] | S t' => (B mod 4) :: digT t' (B / 4) end.
Lemma digT_len t : forall B, length (digT t B) = t.
Proof. induction t as [|t IH]; intro B; [reflexivity|]. cbn [digT length]. rewrite IH. reflexivity. Qed.
Lemma digT_D4 t : forall B, D4 (digT t B).
Proof.
  induction t as [|t IH]; intro B; [constructor|]. cbn [digT]. constructor; [apply N.mod_lt; lia | apply IH].
Qed.
Lemma digT_val t : forall B, B < p4 t -> val4 (digT t B) = B.
Proof.
  induction t as [|t IH]; intros B HB.
  - change (p4 0) with 1 in HB. cbn [digT val4]. lia.
  - cbn [digT val4]. rewrite pow4_S in HB. rewrite IH by (apply N.Div0.div_lt_upper_bound; lia).
    pose proof (N.div_mod B 4 ltac:(lia)). lia.
Qed.
Theorem exc_add A B t : B < p4 t -> exc (A * p4 t + B) = (exc A + exc B)%Z.
Proof.
  intro HB. unfold exc.
  destruct (digN_spec (A * p4 t + B)) as [V1 F1]. destruct (digN_spec A) as [V2 F2]. destruct (digN_spec B) as [V3 F3].
  transitivity (excL (digT t B ++ digN A)).
  - apply excL_val; [exact F1 | apply Forall_app; split; [apply digT_D4 | exact F2] |].
    rewrite V1, val4_app, digT_len, (digT_val t B HB), V2. lia.
  - rewrite excL_app. rewrite (excL_val (digT t B) (digN B) (digT_D4 t B) F3) by (rewrite (digT_val t B HB), V3; reflexivity).
    lia.
Qed.
Lemma exc_3s t : exc (p4 t - 1) = 0%Z.
Proof.
  induction t as [|t IH]; [reflexivity|].
  replace (p4 (S t) - 1) with (3 * p4 t + (p4 t - 1)) by (rewrite pow4_S; pose proof (p4_pos t); lia).
  rewrite exc_add by (pose proof (p4_pos t); lia). rewrite IH. reflexivity.
Qed.
Lemma dlo_ed d : d < 4 -> Z.of_N (lin3s11_train.dlo d) = (3 + ed d)%Z.
Proof.
  intro Hd. assert (C : d = 0 \/ d = 1 \/ d = 2 \/ d = 3) by lia.
  destruct C as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.
Lemma sumN0_exc l : forall h, D4 l -> val4 l < p4 h ->
  Z.of_N (lin3s11_train.sumN0 l h) = (3 * Z.of_nat h + excL l)%Z.
Proof.
  induction l as [|d l IH]; intros h HF Hv.
  - rewrite lin3s11_train.sumN0_nil. cbn [excL]. lia.
  - inversion HF as [|? ? Hd Hl]; subst. destruct h as [|h].
    + change (p4 0) with 1 in Hv. rewrite (excL_zero (d :: l) HF ltac:(lia)). reflexivity.
    + rewrite lin3s11_train.sumN0_cons, N2Z.inj_add. cbn [val4] in Hv. rewrite pow4_S in Hv.
      rewrite (IH h Hl ltac:(lia)). cbn [excL]. rewrite Nat2Z.inj_succ.
      rewrite (dlo_ed d Hd). lia.
Qed.
Theorem sdV_exc P V : V mod 4 = 0 -> V < 4 * p4 (S P) -> Z.of_N (sdV P V) = (3 * Z.of_nat (S P) + exc V)%Z.
Proof.
  intros H4 Hlt. unfold sdV. rewrite lin3s11_train.sumLo_eq, N.add_0_l. unfold exc.
  destruct (digN_spec V) as [Hv HF]. destruct (digN V) as [|d0 l].
  - cbn [tl excL]. rewrite lin3s11_train.sumN0_nil. lia.
  - inversion HF as [|? ? Hd Hl]; subst. cbn [tl val4 excL] in *.
    assert (E0 : d0 = 0).
    { assert (H4' : (d0 + val4 l * 4) mod 4 = 0) by (rewrite <- H4; f_equal; lia).
      rewrite N.Div0.mod_add, N.mod_small in H4' by exact Hd. exact H4'. }
    subst d0. rewrite (sumN0_exc l (S P) Hl ltac:(lia)). cbn. lia.
Qed.
Section Fam.
Variables (w t0 : nat) (cT m1 X0 s : N).
Hypothesis HcT : 1 <= cT.
Hypothesis E1 : 5 * X0 + 5 * s + 1 = p4 t0.
Fixpoint Xf (k : nat) : N := match k with O => X0 | S k' => Xf k' + 3 * p4 (t0 + 2 * k') end.
Definition Vf (k : nat) : N := p4 (S w) * (cT * p4 (2 * k) - 1) + m1 * p4 (t0 + 2 * k) + Xf k.
Lemma p4_2S a k : p4 (a + 2 * S k) = 16 * p4 (a + 2 * k).
Proof. replace (a + 2 * S k)%nat with (S (S (a + 2 * k))) by lia. rewrite !pow4_S. lia. Qed.
Lemma Xf_inv k : 5 * Xf k + 5 * s + 1 = p4 (t0 + 2 * k).
Proof.
  induction k as [|k IH]; [rewrite Nat.mul_0_r, Nat.add_0_r; exact E1|].
  cbn [Xf]. rewrite p4_2S. lia.
Qed.
Lemma Xf_lt k : Xf k < p4 (t0 + 2 * k).
Proof. pose proof (Xf_inv k). lia. Qed.
Lemma exc_Xf k : exc (Xf k) = exc X0.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [Xf]. rewrite N.add_comm, (exc_add 3 (Xf k) _ (Xf_lt k)), IH. reflexivity.
Qed.
Lemma Vf_S k : Vf (S k) = 16 * Vf k + (15 * p4 (S w) + 15 * s + 3).
Proof.
  unfold Vf. cbn [Xf]. pose proof (p4_2S 0 k) as E20. change (0 + 2 * S k)%nat with (2 * S k)%nat in E20.
  change (0 + 2 * k)%nat with (2 * k)%nat in E20. rewrite E20, (p4_2S t0 k). clear E20. pose proof (Xf_inv k) as EI.
  set (T := p4 (t0 + 2 * k)) in *. set (A := p4 (2 * k)) in *. set (Wp := p4 (S w)) in *.
  assert (HA : 1 <= A) by (unfold A; apply p4_pos).
  assert (Ha : exists a', cT * A = a' + 1).
  { exists (cT * A - 1). assert (1 * 1 <= cT * A) by (apply N.mul_le_mono; assumption). lia. }
  destruct Ha as [a' Ea]. replace (cT * (16 * A)) with (16 * (cT * A)) by (clear - A;lia). rewrite Ea.
  replace (16 * (a' + 1) - 1) with (16 * a' + 15) by lia. replace (a' + 1 - 1) with a' by lia.
  clearbody T A Wp. clear - EI. lia.
Qed.
Theorem exc_Vf k : (m1 + 1) * p4 (t0 + 2 * k) <= p4 (S w) -> exc (Vf k) = (exc (cT - 1) + exc m1 + exc X0)%Z.
Proof.
  intro Hsz. unfold Vf. pose proof (Xf_lt k) as HX.
  rewrite (N.mul_comm (p4 (S w))), <- N.add_assoc.
  rewrite exc_add by (clear - HX Hsz; lia). rewrite (exc_add m1 (Xf k) _ HX), exc_Xf.
  assert (HA : 1 <= p4 (2 * k)) by apply p4_pos.
  assert (Hc : exists c', cT = c' + 1) by (exists (cT - 1); clear - HcT; lia).
  destruct Hc as [c' Ec].
  replace (cT * p4 (2 * k) - 1) with ((cT - 1) * p4 (2 * k) + (p4 (2 * k) - 1))
    by (rewrite Ec; replace (c' + 1 - 1) with c' by (clear;lia); clear - HA; lia).
  rewrite exc_add by (clear - HA; lia). rewrite exc_3s. lia.
Qed.
End Fam.
Section Reg.
Variables (P j : nat) (d G0 : N) (n : nat) (kc : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HC : (0 <= Cz P)%Z.
Hypothesis HG0 : 1 <= G0.
Hypothesis Hdiv : (15 * G0 + d) mod p4 (S j) = 0.
Hypothesis Hmax : gk d G0 n <= Cn P.
Hypothesis Hlt : Cn P - G0 < 2 * p4 (S P).
Hypothesis Hwin : passB P j ((Cn P - G0) mod p4 (S j)) = true.
Lemma Vk_facts k : (k <= n)%nat ->
  Vk P d G0 k = Tv (Bk P d G0 k) /\ (Z.of_N (Vk P d G0 k) = V0 P + 2 * Z.of_N (gk d G0 k))%Z /\
  Vk P d G0 k mod 4 = 0 /\ Vk P d G0 k < 4 * p4 (S P) /\ sD (Bk P d G0 k) = sdV P (Vk P d G0 k).
Proof.
  intro Hk. destruct (res_pass P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hk) as (_ & _ & _ & H4 & _).
  pose proof (gk_le P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k n Hk) as Hle.
  pose proof (gk_le P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin 0 k ltac:(lia)) as Hge. cbn [gk] in Hge.
  pose proof (Yk_mod P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hk) as EM.
  assert (HY4 : Yk P d G0 k mod 4 = 0) by (apply (passB_mod4 P j); rewrite EM; exact Hwin).
  assert (HY : Yk P d G0 k < 2 * p4 (S P)) by (unfold Yk; clear - Hge Hlt; lia).
  assert (Hgc : gk d G0 k <= Cn P) by (clear - Hle Hmax; lia).
  assert (EV : Vk P d G0 k = Tv (Bk P d G0 k)) by (unfold Vk; clear - H4; lia).
  split; [exact EV|].
  split.
  { assert (EY : (Z.of_N (Yk P d G0 k) = Cz P - Z.of_N (gk d G0 k))%Z).
    { unfold Yk. rewrite N2Z.inj_sub by exact Hgc. unfold Cn. rewrite Z2N.id by exact HC. reflexivity. }
    rewrite EV. apply (f_equal Z.of_N) in H4. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Zr in H4.
    change (Z.of_N 2) with 2%Z in H4. change (Z.of_N 8) with 8%Z in H4. change (Z.of_N 4) with 4%Z in H4.
    unfold V0. clear - H4 EY. lia. }
  split.
  { unfold Vk. pose proof (N.div_mod (Yk P d G0 k) 4 ltac:(clear; lia)) as D. rewrite HY4, N.add_0_r in D.
    rewrite pow4_S. rewrite D. generalize (Yk P d G0 k / 4). intro y. generalize (p4 P). intro q.
    replace (4 * (4 * q) - 8 - 2 * (4 * y)) with ((4 * q - 2 - 2 * y) * 4) by (clear; lia). apply N.Div0.mod_mul. }
  split; [unfold Vk; pose proof (p4_pos (S P)) as Hp; clear - Hp; lia|].
  unfold Bk, hk, wk. rewrite (chB_low P _ HP HY4 HY). fold (Vk P d G0 k).
  unfold sdV. rewrite lin3s11_train.sumLo_eq, lin3s11_train.sD_lowW. symmetry. apply N.add_0_l.
Qed.
Variables (r w t0 : nat) (cT m1 X0 s : N).
Hypothesis Hr : (r <= n)%nat.
Hypothesis HcT : 1 <= cT.
Hypothesis E1 : 5 * X0 + 5 * s + 1 = p4 t0.
Hypothesis E0 : Vk P d G0 r = Vf w t0 cT m1 X0 0.
Hypothesis E2 : (2 * Z.of_N d - 15 * V0 P = 15 * 4 ^ Z.of_nat (S w) + 15 * Z.of_N s + 3)%Z.
Hypothesis Hsz : (m1 + 1) * p4 (t0 + 2 * (n - r)) <= p4 (S w).
Lemma Vk_Vf q : (r + q <= n)%nat -> Vk P d G0 (r + q) = Vf w t0 cT m1 X0 q.
Proof.
  induction q as [|q IH]; intro Hq; [rewrite Nat.add_0_r; exact E0|].
  specialize (IH ltac:(lia)).
  destruct (Vk_facts (r + q) ltac:(clear - Hq;lia)) as (_ & Z1 & _). destruct (Vk_facts (r + S q) Hq) as (_ & Z2 & _).
  replace (r + S q)%nat with (S (r + q)) in * by lia. cbn [gk] in Z2.
  apply N2Z.inj. rewrite Z2, (Vf_S w t0 cT m1 X0 s HcT E1 q), <- IH.
  rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Zr, Z1.
  change (Z.of_N 16) with 16%Z. change (Z.of_N 15) with 15%Z. change (Z.of_N 3) with 3%Z.
  clear - E2. lia.
Qed.
Theorem reg_family k : (r <= k)%nat -> (k <= n)%nat -> sD (Bk P d G0 k) = sD (Bk P d G0 r).
Proof.
  intros Hrk Hk.
  assert (X : forall q, (r + q <= n)%nat ->
            Z.of_N (sD (Bk P d G0 (r + q))) = (3 * Z.of_nat (S P) + (exc (cT - 1) + exc m1 + exc X0))%Z).
  { intros q Hq. destruct (Vk_facts (r + q) Hq) as (_ & _ & F3 & F4 & F5).
    rewrite F5, (sdV_exc P _ F3 F4), (Vk_Vf q Hq). f_equal. apply (exc_Vf w t0 cT m1 X0 s HcT E1).
    eapply N.le_trans; [|exact Hsz]. apply N.mul_le_mono_l. apply N.pow_le_mono_r; (first [clear - E2 HG0 HP Hdiv Hq; lia | clear; lia | lia]). }
  apply N2Z.inj. pose proof (X 0%nat ltac:(clear - Hr;lia)) as X0'. rewrite Nat.add_0_r in X0'.
  pose proof (X (k - r)%nat ltac:((clear - E2 HG0 HP Hdiv Hk Hr; lia))) as Xk. replace (r + (k - r))%nat with k in Xk by (clear - E2 HG0 HP Hdiv Hrk; lia). congruence.
Qed.
End Reg.
Definition famB (P : nat) (d G0 : N) (n r w t0 : nat) (cT m1 X0 s : N) : bool :=
  Nat.leb r n && (1 <=? cT) && (5 * X0 + 5 * s + 1 =? p4 t0)
  && (4 * p4 (S P) - 8 - 2 * (Cn P - gk d G0 r) =? p4 (S w) * (cT * 1 - 1) + m1 * p4 t0 + X0)
  && (2 * Z.of_N d - 15 * V0 P =? 15 * 4 ^ Z.of_nat (S w) + 15 * Z.of_N s + 3)%Z
  && ((m1 + 1) * p4 (t0 + 2 * (n - r)) <=? p4 (S w)).
Definition resB1 (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z) (r w t0 : nat) (cT m1 X0 s : N) : bool :=
  resB0 P j k0 d G0 n m && regL P d G0 n kc (S r) && famB P d G0 n r w t0 cT m1 X0 s.
Theorem resB1_ok P j k0 d G0 n m kc r w t0 cT m1 X0 s :
  resB1 P j k0 d G0 n m kc r w t0 cT m1 X0 s = true -> resB P j k0 d G0 n m kc = true.
Proof.
  intro H. unfold resB1 in H. apply andb_prop in H as [H HF]. apply andb_prop in H as [H0 HR].
  unfold resB. rewrite H0. cbn [andb].
  destruct (resB0_parts P j k0 d G0 n m H0) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _).
  unfold famB in HF. repeat (apply andb_prop in HF as [HF ?]).
  match goal with
  | H1 : (_ <=? p4 (S w)) = true, H2 : (_ =? _)%Z = true, H3 : (_ =? _ + X0) = true, H4 : (_ =? p4 t0) = true,
    H5 : (1 <=? cT) = true |- _ => rename H1 into A1, H2 into A2, H3 into A3, H4 into A4, H5 into A5
  end.
  apply Nat.leb_le in HF. apply N.leb_le in A1, A5. apply Z.eqb_eq in A2. apply N.eqb_eq in A3, A4.
  assert (E0 : Vk P d G0 r = Vf w t0 cT m1 X0 0).
  { unfold Vk, Vf, Yk. cbn [Xf]. rewrite Nat.mul_0_r, Nat.add_0_r. change (p4 0) with 1. exact A3. }
  unfold regL. cbv zeta. apply forallb_forall. intros k Hk. apply in_seq in Hk.
  rewrite gkL_nth by (clear - Hk;lia).
  destruct (Nat.le_gt_cases k r) as [Hkr | Hkr].
  - exact (regL_nth P d G0 n kc (S r) HR k ltac:((clear - Hkr;lia)) ltac:((clear - Hm Hk;lia))).
  - pose proof (regL_nth P d G0 n kc (S r) HR r ltac:(lia) HF) as Rr.
    assert (Hkn : (k <= n)%nat) by (clear - Hm Hk;lia).
    pose proof (reg_family P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin r w t0 cT m1 X0 s HF A5 A4 E0 A2 A1 k ltac:(lia) Hkn) as EF.
    destruct (Vk_facts P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hkn) as (_ & _ & _ & _ & S1).
    destruct (Vk_facts P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin r HF) as (_ & _ & _ & _ & S2).
    unfold regG in Rr |- *. fold (Yk P d G0 k). fold (Vk P d G0 k). fold (Yk P d G0 r) in Rr. fold (Vk P d G0 r) in Rr.
    rewrite <- S1, EF, S2. exact Rr.
Qed.
End lin3e21_reg.

Module lin3e36_cells.
Import lin3e19_can lin3e21_reg.
Local Open Scope N_scope.
Lemma exc_shift A t : exc (A * p4 t) = exc A.
Proof.
  pose proof (exc_add A 0 t ltac:(pose proof (p4_pos t); lia)) as H. rewrite N.add_0_r in H. rewrite H.
  change (exc 0) with 0%Z. lia.
Qed.
Lemma exc_c1 ka : (3 <= ka)%nat -> exc (120 * p4 ka + 347) = (-2)%Z.
Proof.
  intro H. destruct (Nat.eq_dec ka 3) as [->|H3]; [vm_compute; reflexivity|].
  destruct (Nat.eq_dec ka 4) as [->|H4]; [vm_compute; reflexivity|].
  replace ka with ((ka - 5) + 5)%nat by lia. rewrite p4_add.
  replace (120 * (p4 (ka - 5) * p4 5) + 347) with ((120 * p4 (ka - 5)) * p4 5 + 347) by lia.
  rewrite exc_add by (vm_compute; reflexivity). rewrite exc_shift. vm_compute. reflexivity.
Qed.
Lemma exc_m1 ka b : (3 <= ka)%nat -> b < 256 -> exc (48 * p4 ka + b) = exc b.
Proof.
  intros H Hb. replace ka with ((ka - 2) + 2)%nat by lia. rewrite p4_add.
  replace (48 * (p4 (ka - 2) * p4 2) + b) with ((3 * p4 (ka - 2)) * p4 4 + b) by (change (p4 4) with 256; change (p4 2) with 16; lia).
  rewrite exc_add by exact Hb.
  replace (3 * p4 (ka - 2)) with (3 * p4 (ka - 2)) by reflexivity. rewrite exc_shift. change (exc 3) with 0%Z. lia.
Qed.
Fixpoint Xr (b : N) (n : nat) : N := match n with O => b | S n' => 16 * Xr b n' + 88 end.
Lemma exc_Xr5 b : forall n, exc (Xr b n + 5) = (exc (b + 5) - Z.of_nat n)%Z.
Proof.
  induction n as [|n IH]; [cbn [Xr]; lia|]. cbn [Xr].
  replace (16 * Xr b n + 88 + 5) with ((Xr b n + 5) * p4 2 + 13) by (change (p4 2) with 16; lia).
  rewrite exc_add by (vm_compute; reflexivity). rewrite IH. change (exc 13) with (-1)%Z. lia.
Qed.
Lemma exc_XrS b n : exc (Xr b (S n)) = (exc (b + 5) - Z.of_nat n + 1)%Z.
Proof.
  cbn [Xr]. replace (16 * Xr b n + 88) with ((Xr b n + 5) * p4 2 + 8) by (change (p4 2) with 16; lia).
  rewrite exc_add by (vm_compute; reflexivity). rewrite exc_Xr5. change (exc 8) with 1%Z. lia.
Qed.
Definition Xo := Xr 11736.
Definition Xe := Xr 7640.
Definition To := Xr 3544.
Lemma exc_Xo n : exc (Xo n) = (- Z.of_nat n)%Z.
Proof. destruct n as [|n]; [vm_compute; reflexivity|]. unfold Xo. rewrite exc_XrS. change (exc (11736 + 5)) with (-2)%Z. lia. Qed.
Lemma exc_Xe n : exc (Xe n) = (- 2 - Z.of_nat n)%Z.
Proof. destruct n as [|n]; [vm_compute; reflexivity|]. unfold Xe. rewrite exc_XrS. change (exc (7640 + 5)) with (-4)%Z. lia. Qed.
Lemma exc_To n : exc (To n) = (- 1 - Z.of_nat n)%Z.
Proof. destruct n as [|n]; [vm_compute; reflexivity|]. unfold To. rewrite exc_XrS. change (exc (3544 + 5)) with (-3)%Z. lia. Qed.
Fixpoint lr (b : N) (n : nat) : N := match n with O => b | S n' => 16 * lr b n' + 5 end.
Lemma Xr_eq b l0 e0 q : 5 * b + 5 * (64 * l0 + 27) + 1 = q * e0 ->
  forall n, 5 * Xr b n + 5 * (64 * lr l0 n + 27) + 1 = q * (e0 * 16 ^ N.of_nat n).
Proof.
  intros H0. induction n as [|n IH]; [cbn [Xr lr]; rewrite N.mul_1_r; exact H0|].
  cbn [Xr lr]. replace (N.of_nat (S n)) with (N.succ (N.of_nat n)) by lia. rewrite N.pow_succ_r'.
  revert IH. generalize (16 ^ N.of_nat n), (Xr b n), (lr l0 n). intros E x l IH.
  replace (q * (e0 * (16 * E))) with (16 * (q * (e0 * E))) by lia. rewrite <- IH. lia.
Qed.
End lin3e36_cells.

Module lin3e36_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e19_head lin3e19_can lin3e19_cert lin3e21_pass lin3e22_climb lin3e35_wok lin3e35_mwin.
Local Open Scope N_scope.
Fixpoint alt (x y : ps) (t : list ps) (m : nat) : list ps := match m with O => t | S m' => x :: y :: alt x y t m' end.
Lemma alt_len x y t : forall m, length (alt x y t m) = (2 * m + length t)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [alt length]. rewrite IH. lia. Qed.
Lemma alt_NF x y t : nfz x = true -> nfz y = true -> NF t -> forall m, NF (alt x y t m).
Proof. intros Hx Hy Ht. induction m as [|m IH]; [exact Ht|]. cbn [alt]. repeat constructor; assumption. Qed.
Lemma alt_Tv x y t : forall m,
  15 * Tv (alt x y t m) + (4 * tdg x + tdg y) * p4 (S (length t)) = 15 * Tv t + (4 * tdg x + tdg y) * p4 (S (2 * m + length t)).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [alt Tv length]. rewrite alt_len.
  replace (N.of_nat (S (S (2 * m + length t)))) with (N.succ (N.of_nat (S (2 * m + length t)))) by lia.
  replace (N.of_nat (S (2 * S m + length t))) with (N.succ (N.succ (N.of_nat (S (2 * m + length t))))) by lia.
  rewrite !N.pow_succ_r'. revert IH. generalize (4 ^ N.of_nat (S (2 * m + length t))), (Tv (alt x y t m)), (4 ^ N.of_nat (S (length t))), (Tv t).
  intros a b c d IH. lia.
Qed.
Lemma okS_B v l s : okS v = Some (l, s) -> okS (pB :: v) = Some (4 * l + 1, s + l - 1).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_altCD t l s : okS t = Some (l, s) -> forall m, exists s', okS (alt pC pD t m) = Some (LpN (length (alt pC pD t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [alt]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [alt okS length]. rewrite E. eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma okS_altAC t l s : okS t = Some (l, s) -> forall m, exists s', okS (alt lin3k_phi.pA pC t m) = Some (LpN (length (alt lin3k_phi.pA pC t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [alt]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [alt length]. pose proof (LpN_pos (length (alt lin3k_phi.pA pC t m))) as Hp.
    pose proof (okS_C _ _ _ E) as E1. pose proof (okS_A _ _ _ E1 ltac:(lia)) as E2. rewrite E2.
    eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma rpf_altCD f t : forall m, rpf f 1 (alt pC pD t m) = alt lin3k_phi.pA pC (rpf f 1 t) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [alt rpf phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma Tv_top x v : (Tv (x :: v) / p4 (length (x :: v))) mod 4 = tdg x.
Proof.
  cbn [Tv length]. pose proof (lin3s7_blk.Tv_bnd v) as B.
  set (q := p4 (S (length v))) in *.
  replace (tdg x * q + Tv v) with (Tv v + tdg x * q) by lia.
  rewrite N.div_add by lia. rewrite (N.div_small (Tv v) q) by lia. rewrite N.add_0_l.
  apply N.mod_small. destruct x; cbn; lia.
Qed.
Lemma Tv_lt w : Tv w < p4 (S (length w)).
Proof. pose proof (lin3s7_blk.Tv_bnd w). lia. Qed.
Lemma passB_word P j w : NF w -> length w = j -> (1 <= j)%nat -> (j <= P)%nat -> 4 * N.of_nat (S P) + 7 <= p4 j ->
  tdg (hd pD w) <> 3 -> okb w = true -> w0okB (WRof w) = true -> passB P j (Tv w) = true.
Proof.
  intros Hn Hl H1 H2 H3 Ht Ho Hw. unfold passB. rewrite Tv_mod4. subst j. rewrite (lowW_Tv w Hn), Ho, Hw.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (N.leb_le _ _) H3).
  destruct w as [|x v]; [cbn in H1; lia|]. rewrite Tv_top. cbn [hd] in Ht.
  rewrite (proj2 (N.eqb_neq _ _) Ht). reflexivity.
Qed.
Lemma winB_word n k0 j w we : NF w -> length w = j -> (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat ->
  8 * N.of_nat n + 7 <= p4 k0 -> tdg (hd pD w) <> 3 -> okb w = true -> w0okB (W0of w) = true ->
  NF we -> length we = j -> (p4 (S j) - (2 * Tv w) mod p4 (S j)) mod p4 (S j) = Tv we -> tdg (hd pD we) <> 3 -> okb we = true ->
  winB n k0 j (Tv w) = true.
Proof.
  intros Hn Hl H1 H2 H3 H4 Ht Ho Hw Hne Hle He Hte Hoe. unfold winB. cbv zeta. rewrite He, Tv_mod4.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Nat.leb_le _ _) H3), (proj2 (N.leb_le _ _) H4).
  assert (Hj : (1 <= j)%nat) by (clear - H1 H2; lia). subst j.
  replace (lowW (Tv we) (length w)) with we by (rewrite <- Hle; symmetry; apply lowW_Tv; exact Hne).
  rewrite (lowW_Tv w Hn), Ho, Hw, Hoe.
  destruct w as [|x v]; [cbn in Hj; lia|]. destruct we as [|xe ve]; [cbn in Hle; (clear - Hle; lia)|].
  rewrite Tv_top. rewrite <- Hle, Tv_top. cbn [hd] in Ht, Hte.
  rewrite (proj2 (N.eqb_neq _ _) Ht), (proj2 (N.eqb_neq _ _) Hte). reflexivity.
Qed.
Definition wYK (od : bool) (p : nat) : list ps := (if od then [pB; pB] else [pC; lin3k_phi.pA; pD]) ++ alt pC pD [] p.
Definition wRK (od : bool) (p : nat) : list ps := (if od then [pB] else [pD; pC]) ++ alt lin3k_phi.pA pC [pB] p.
Definition wEK (od : bool) (p : nat) : list ps := (if od then [pB] else [pD; pC]) ++ alt lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1).
Definition jW (od : bool) (p : nat) : nat := if od then (2 * p + 2)%nat else (2 * p + 3)%nat.
Lemma wY_len od p : length (wYK od p) = jW od p.
Proof. unfold wYK, jW. rewrite length_app, alt_len. destruct od; cbn [length]; lia. Qed.
Lemma wE_len od p : (1 <= p)%nat -> length (wEK od p) = jW od p.
Proof. intro H. unfold wEK, jW. rewrite length_app, alt_len. destruct od; cbn [length]; lia. Qed.
Lemma wY_NF od p : NF (wYK od p).
Proof. unfold wYK. apply NF_app. split; [destruct od; repeat constructor|]. apply alt_NF; try reflexivity. constructor. Qed.
Lemma wE_NF od p : NF (wEK od p).
Proof. unfold wEK. apply NF_app. split; [destruct od; repeat constructor|]. apply alt_NF; try reflexivity. repeat constructor. Qed.
Lemma wY_hd od p : tdg (hd pD (wYK od p)) <> 3.
Proof. destruct od; cbn; lia. Qed.
Lemma wE_hd od p : tdg (hd pD (wEK od p)) <> 3.
Proof. destruct od; cbn; lia. Qed.
Lemma wY_ok od p : okb (wYK od p) = true.
Proof.
  destruct (okS_altCD [] 1 0 eq_refl p) as (s & E & _). unfold wYK. destruct od; cbn [app].
  - exact (okS_okb _ _ _ (okS_B _ _ _ (okS_B _ _ _ E))).
  - pose proof (LpN_pos (length (alt pC pD [] p))).
    exact (okS_okb _ _ _ (okS_C _ _ _ (okS_A _ _ _ (okS_D _ _ _ E) ltac:(lia)))).
Qed.
Lemma wR_ok od p : okb (wRK od p) = true.
Proof.
  destruct (okS_altAC [pB] 5 0 eq_refl p) as (s & E & _). unfold wRK. destruct od; cbn [app].
  - exact (okS_okb _ _ _ (okS_B _ _ _ E)).
  - exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ E))).
Qed.
Lemma wE_ok od p : okb (wEK od p) = true.
Proof.
  destruct (okS_altAC [lin3k_phi.pA; pB; pD] 85 6 eq_refl (p - 1)) as (s & E & _). unfold wEK. destruct od; cbn [app].
  - exact (okS_okb _ _ _ (okS_B _ _ _ E)).
  - exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ E))).
Qed.
Lemma wY_WR od p : WRof (wYK od p) = wRK od p.
Proof. unfold wYK, wRK, WRof. destruct od; cbn [app rpf phi_ plo mk]; rewrite rpf_altCD; reflexivity. Qed.
Lemma wY_W0 od p : W0of (wYK od p) = wRK od p.
Proof. unfold wYK, wRK, W0of. destruct od; cbn [app rpf phi_ plo mk]; rewrite rpf_altCD; reflexivity. Qed.
Lemma wR_w0 od p : w0okB (wRK od p) = true.
Proof. pose proof (wR_ok od p) as H. unfold wRK in *. destruct od; cbn [app w0okB isAb negb andb] in *; exact H. Qed.
Lemma wY_Tv od p : 15 * Tv (wYK od p) + 16 = (if od then 616 else 1696) * p4 (2 * p).
Proof.
  unfold wYK. rewrite Tv_app, alt_len. cbn [length]. rewrite Nat.add_0_r.
  pose proof (alt_Tv pC pD [] p) as T. cbn [Tv tdg length] in T. rewrite Nat.add_0_r in T.
  replace (N.of_nat (S (2 * p))) with (N.succ (N.of_nat (2 * p))) in T by lia. rewrite N.pow_succ_r' in T.
  change (4 ^ N.of_nat 1) with 4 in T.
  revert T. generalize (Tv (alt pC pD [] p)), (p4 (2 * p)). intros a v T. destruct od; cbn [Tv tdg length]; change (4 ^ N.of_nat 3) with 64;
    change (4 ^ N.of_nat 2) with 16; change (4 ^ N.of_nat 1) with 4; lia.
Qed.
Lemma wE_Tv od p : (1 <= p)%nat -> 15 * Tv (wEK od p) = (if od then 688 else 448) * p4 (2 * p) + 32.
Proof.
  intro Hp. unfold wEK. rewrite Tv_app, alt_len. cbn [length].
  pose proof (alt_Tv lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1)) as T. cbn [Tv tdg length] in T.
  replace (2 * (p - 1) + 3)%nat with (S (2 * p)) in * by lia.
  replace (N.of_nat (S (S (2 * p)))) with (N.succ (N.succ (N.of_nat (2 * p)))) in T by lia.
  replace (N.of_nat (S (2 * p))) with (N.succ (N.of_nat (2 * p))) by lia. rewrite !N.pow_succ_r' in *.
  change (4 ^ N.of_nat 4) with 256 in T. change (4 ^ N.of_nat 3) with 64 in T. change (4 ^ N.of_nat 2) with 16 in T.
  change (4 ^ N.of_nat 1) with 4 in T.
  revert T. generalize (Tv (alt lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1))), (p4 (2 * p)). intros a v T.
  destruct od; cbn [Tv tdg length]; change (4 ^ N.of_nat 2) with 16; change (4 ^ N.of_nat 1) with 4; lia.
Qed.
Lemma jW_M od p : p4 (S (jW od p)) = (if od then 64 else 256) * p4 (2 * p).
Proof.
  unfold jW. destruct od.
  - replace (N.of_nat (S (2 * p + 2))) with (N.succ (N.succ (N.succ (N.of_nat (2 * p))))) by lia. rewrite !N.pow_succ_r'. lia.
  - replace (N.of_nat (S (2 * p + 3))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * p)))))) by lia. rewrite !N.pow_succ_r'. lia.
Qed.
Lemma wE_neg od p : (1 <= p)%nat ->
  (p4 (S (jW od p)) - (2 * Tv (wYK od p)) mod p4 (S (jW od p))) mod p4 (S (jW od p)) = Tv (wEK od p).
Proof.
  intro Hp. pose proof (wY_Tv od p) as TY. pose proof (wE_Tv od p Hp) as TE. rewrite jW_M.
  assert (Hv : 16 <= p4 (2 * p)).
  { replace (2 * p)%nat with (2 + (2 * p - 2))%nat by lia. rewrite p4_add. change (p4 2) with 16.
    pose proof (p4_pos (2 * p - 2)). lia. }
  revert TY TE Hv. generalize (Tv (wYK od p)), (Tv (wEK od p)), (p4 (2 * p)). intros y e v TY TE Hv.
  destruct od.
  - assert (E1 : (2 * y) mod (64 * v) = 2 * y - 64 * v).
    { symmetry. apply (N.mod_unique _ _ 1); lia. }
    rewrite E1. replace (64 * v - (2 * y - 64 * v)) with e by (clear - TY TE;lia). apply N.mod_small. clear - TE;lia.
  - assert (E1 : (2 * y) mod (256 * v) = 2 * y) by (apply N.mod_small; lia).
    rewrite E1. replace (256 * v - 2 * y) with e by (clear - TY TE;lia). apply N.mod_small. clear - TE;lia.
Qed.
Theorem pass_wY od p P : (1 <= p)%nat -> (jW od p <= P)%nat -> 4 * N.of_nat (S P) + 7 <= p4 (jW od p) ->
  passB P (jW od p) (Tv (wYK od p)) = true.
Proof.
  intros Hp H1 H2. apply passB_word; try assumption.
  - apply wY_NF. - apply wY_len. - unfold jW; destruct od; lia. - apply wY_hd. - apply wY_ok.
  - rewrite wY_WR. apply wR_w0.
Qed.
Theorem win_wY od p n k0 : (1 <= p)%nat -> (1 <= k0)%nat -> (k0 <= jW od p)%nat -> (2 * k0 + jW od p + 2 <= n)%nat ->
  8 * N.of_nat n + 7 <= p4 k0 -> winB n k0 (jW od p) (Tv (wYK od p)) = true.
Proof.
  intros Hp H1 H2 H3 H4. apply (winB_word n k0 _ _ (wEK od p)); try assumption.
  - apply wY_NF. - apply wY_len. - apply wY_hd. - apply wY_ok. - rewrite wY_W0. apply wR_w0.
  - apply wE_NF. - apply wE_len; exact Hp. - apply wE_neg; exact Hp. - apply wE_hd. - apply wE_ok.
Qed.
End lin3e36_word.

Module lin3e36_res.
Import lin3b1_jump lin3s7_blk lin3e19_can lin3e19_cert lin3e21_pass lin3e21_res lin3e21_chk lin3e21_reg lin3e35_kap lin3e35_cst lin3e35_hcr
 lin3e36_word lin3e36_cells lin3e36_ar.
Local Open Scope N_scope.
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
End lin3e36_res.

Module lin3e36_resK.
Import lin3r_rules lin3t_round lin3k_phi lin3e16_res lin3e19_cert lin3e21_res lin3e21_chk lin3e26_step lin3e30_gen lin3e35_kap lin3e35_hcr lin3e36_deb
 lin3e36_res.
Definition G0K (ka : nat) : N := GK ka (i0K ka).
Definition fitsK (ka nn : nat) : Prop := (1 <= nn)%nat /\ (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat.
Section Kappa.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Let P0 := P0K ka.
Let d := dK ka.
Let G0 := G0K ka.
Let kc := kcK ka.
Let j := (ka + 3)%nat.
Lemma resB_ok : resB P0 j j d G0 nn (nn - 1) kc = true.
Proof. destruct Hfit as [H1 H2]. exact (resB_K ka nn Hk H1 H2). Qed.
Theorem resv_loop_K l0 R :
  cfgR l0 2 (enc (phiO P0 (2 * Lp P0 - 2))) (memR P0 4 (map (fun k => N.to_nat (GK ka (i0K ka + k))) (rev (seq 0 (S nn)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P0 d G0 k, Wk P0 d G0 k)) (seq 0 (S nn)))) 2 (enc (phiO P0 (2 * Lp P0 - 2))) R.
Proof.
  pose proof (resB_loop_deb P0 j j d G0 nn (nn - 1) kc resB_ok l0 R (debB_K ka Hk)) as H.
  assert (Hd : debc P0 = 4%nat) by exact (debc_K ka Hk). rewrite Hd in H.
  replace (map (fun k => N.to_nat (GK ka (i0K ka + k))) (rev (seq 0 (S nn))))
    with (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S nn)))); [exact H|].
  apply map_ext. intro k. unfold d, G0, G0K. rewrite (gk_GK ka Hk). reflexivity.
Qed.
Theorem ResOK_K cnt a : (4 <= a)%nat -> (a + 2 * cnt <= nn + 1)%nat ->
  ResOK P0 (c1Z P0 d kc) (kpZ P0 kc) kc j j (Z.of_nat (rk P0 d G0 (a - 4))) (Z.of_nat (rk P0 d G0 (a - 2))) (chks P0 d G0 a cnt).
Proof.
  intros Ha Hm. destruct Hfit as [H1 _]. exact (ResOK_res P0 j j d G0 nn (nn - 1) kc resB_ok cnt a Ha ltac:(lia)).
Qed.
End Kappa.
End lin3e36_resK.

Module lin3e78_old.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3s7_blk lin3e23_seq lin3e19_land lin3e35_kap lin3e36_deb
 lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e21_pass.
Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma Tv_repA k t : Tv (repeat lin3k_phi.pA k ++ t) + p4 (S (length t)) = p4 (S (k + length t)) + Tv t.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|].
  cbn [repeat app Tv]. rewrite length_app, repeat_length. cbn [tdg].
  replace (S k + length t)%nat with (S (k + length t)) by lia. rewrite (pow4_S (S (k + length t))). lia.
Qed.
Lemma sD_repA k t : sD (repeat lin3k_phi.pA k ++ t) = 3 * N.of_nat k + sD t.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [repeat app sD dlt]. rewrite IH. lia. Qed.
Lemma NF_repA k : NF (repeat lin3k_phi.pA k).
Proof. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst. reflexivity. Qed.
Lemma okW_ext u t : NF (u ++ t) -> okW t -> sD (u ++ t) + 7 + Tv t <= p4 (S (length t)) -> okW (u ++ t).
Proof.
  intros Hn Hok.
  induction u as [|y u IH]; intro Hs; [exact Hok|].
  inversion Hn as [|? ? Hy Hn']; subst.
  cbn [app okW]. split.
  - apply IH; [exact Hn'|]. pose proof (sD_suffix [y] (u ++ t)). cbn [app] in *. lia.
  - destruct y; try exact I; cbn in Hy; try discriminate.
    pose proof (T_rel (u ++ t)) as ET.
    rewrite Tv_app in ET.
    pose proof (Tv_bnd u) as Hu.
    pose proof (lin3e0_fastphi.LpN_q (length (u ++ t))) as HL.
    rewrite length_app in HL |- *.
    replace (N.of_nat (S (length u + length t))) with (N.of_nat (S (length u)) + N.of_nat (length t)) in HL by lia.
    rewrite N.pow_add_r in HL.
    cbn [app sD dlt] in Hs. rewrite (pow4_S (length t)) in Hs.
    set (A := 4 ^ N.of_nat (length t)) in *. set (B := 4 ^ N.of_nat (S (length u))) in *.
    assert (A * Tv u + 4 * A <= B * A) by nia.
    lia.
Qed.
Lemma p4_lin a : (3 <= a)%nat -> 8 * N.of_nat a + 3 <= p4 a.
Proof.
  induction 1 as [|a Ha IH]; [cbn; lia|]. rewrite pow4_S. lia.
Qed.
Definition sO (ka i : nat) : N := 40 * lK ka + 84 + cK ka * Ai i.
Definition wKN (ka : nat) : N := 46 * LpN (ka - 2) + 14.
Lemma wKN_eq ka : N.of_nat (wK ka) = wKN ka.
Proof. unfold wK, wKN. lia. Qed.
Definition OldP (ka i Nw : nat) : Prop :=
  (S Nw <= wK ka)%nat /\ sO ka i < p4 (S Nw) /\ okW (lowW (p4 (S Nw) - sO ka i) Nw) /\
  3 * N.of_nat (wK ka - 1 - Nw) + sD (lowW (p4 (S Nw) - sO ka i) Nw) + 7 <= sO ka i.
Section Old.
Variables (ka i Nw : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hi : (i <= S (i0K ka))%nat.
Hypothesis HB : OldP ka i Nw.
Let P := P0K ka.
Let d := dK ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Let E := Z.of_N (16 ^ N.of_nat i).
Let A := Z.of_N (Ai i).
Let Y := Cn P - GK ka i.
Let m := wK ka.
Let s := sO ka i.
Let t := lowW (p4 (S Nw) - s) Nw.
Lemma o_parts : (S Nw <= m)%nat /\ s < p4 (S Nw) /\ okW t /\ 3 * N.of_nat (m - 1 - Nw) + sD t + 7 <= s.
Proof. exact HB. Qed.
Lemma o_AE : (5 * A + 1 = E)%Z.
Proof. unfold A, E. rewrite <- (Ai_5 i). lia. Qed.
Lemma o_E1 : (1 <= E)%Z.
Proof. unfold E. pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)). lia. Qed.
Lemma o_sz : (256 * ((3 * l + 1) * E) <= W)%Z.
Proof.
  pose proof (Pb_val ka Hk) as EP. pose proof (lK_lin ka Hk) as L.
  assert (H : (4 * i + 2 * ka + 8 <= PbK ka)%nat).
  { unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2). lia. }
  pose proof (W_sz ka Hk i H) as X. unfold l, W, E. rewrite <- (uZ ka Hk). lia.
Qed.
Lemma o_sZ : Z.of_N s = (40 * l + 84 + cz l * A)%Z.
Proof. unfold s, sO. rewrite !N2Z.inj_add, !N2Z.inj_mul, (cZ ka Hk). reflexivity. Qed.
Lemma o_lW : (21 <= l)%Z /\ (3 * l + 1 <= W)%Z.
Proof. split; [apply (lZ ka Hk) | apply (WuZ ka Hk)]. Qed.
Lemma o_C0 : (0 <= Cz P)%Z.
Proof.
  destruct o_lW as [Hl HW]. unfold P. rewrite (CzZ ka Hk). fold l W. unfold Czz.
  assert (H : (W * 64 <= W * W)%Z) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma o_le : GK ka i <= Cn P.
Proof.
  apply N2Z.inj_le. rewrite (GKZ ka Hk). fold l W E A.
  destruct o_lW as [Hl HW]. pose proof o_C0 as HC.
  unfold Cn. rewrite Z2N.id by exact HC. unfold P. rewrite (CzZ ka Hk). fold l W.
  apply sz_gmax; [exact Hl | apply o_E1 | apply o_AE | apply o_sz].
Qed.
Lemma o_YZ : Z.of_N Y = (2 * (W * W) + 2 * W - 2 * cz l * W * E - Z.of_N s)%Z.
Proof.
  unfold Y. rewrite (N2Z.inj_sub _ _ o_le), (GKZ ka Hk). fold l W E A.
  unfold Cn. rewrite Z2N.id by exact o_C0. unfold P. rewrite (CzZ ka Hk). fold l W. rewrite o_sZ. unfold Czz, Gz. ring.
Qed.
Lemma o_Wm : WK ka = p4 m.
Proof. pose proof (W_w ka Hk) as H. fold m in H. rewrite pow4_S in H. lia. Qed.
Lemma o_m1 : (1 <= m)%nat.
Proof. destruct o_parts as (H & _). lia. Qed.
Let W4 := Z.of_N (p4 (m - 1)).
Let cq := (87 + 30 * (3 * l + 1))%Z.
Let s4 := (10 * lK ka + 21 + (87 + 30 * uK ka) * Ai i)%N.
Lemma o_W4 : (W = 4 * W4)%Z /\ (1 <= W4)%Z.
Proof.
  pose proof o_m1. unfold W, W4. rewrite o_Wm. replace m with (S (m - 1)) at 1 by lia. rewrite pow4_S.
  pose proof (lin3e19_can.p4_pos (m - 1)). lia.
Qed.
Lemma o_s4 : s = 4 * s4.
Proof. unfold s, sO, s4, cK. lia. Qed.
Lemma o_czE : (2 * (cz l * E) <= W)%Z /\ (1 <= cz l * E)%Z.
Proof.
  destruct o_lW as [Hl HW]. pose proof o_sz as S1.
  assert (H64 : (64 * E <= (3 * l + 1) * E)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
  unfold cz. replace ((348 + 120 * (3 * l + 1)) * E)%Z with (348 * E + 120 * ((3 * l + 1) * E))%Z by ring.
  lia.
Qed.
Lemma o_sW : s < p4 m.
Proof.
  destruct o_parts as (H1 & H2 & _).
  assert (p4 (S Nw) <= p4 m) by (apply N.pow_le_mono_r; lia). lia.
Qed.
Lemma o_dec : exists tt : Z, (0 <= tt)%Z /\ (Z.of_N Y = 4 * W * tt + (2 * W - Z.of_N s))%Z.
Proof.
  destruct o_W4 as [EW HW4]. destruct o_czE as [HC1 HC2].
  exists (2 * W4 - 2 * (cq * E))%Z. split.
  - assert (Ec : (cz l * E = 4 * (cq * E))%Z) by (unfold cz, cq; ring). lia.
  - rewrite o_YZ. rewrite EW at 2. unfold cz, cq. ring.
Qed.
Lemma o_mod4 : Y mod 4 = 0.
Proof.
  destruct o_dec as (tt & Ht & EY). destruct o_W4 as [EW HW4]. pose proof o_sW as SW. rewrite <- o_Wm in SW.
  assert (E4 : (Z.of_N Y = 4 * (W * tt + (2 * W4 - Z.of_N s4)))%Z) by (rewrite EY, o_s4, N2Z.inj_mul; change (Z.of_N 4) with 4%Z; lia).
  assert (EN : Y = 4 * Z.to_N (W * tt + (2 * W4 - Z.of_N s4))) by lia.
  rewrite EN, N.mul_comm. apply N.Div0.mod_mul.
Qed.
Lemma o_modm : Y mod p4 (S m) = 2 * p4 m - s.
Proof.
  destruct o_dec as (tt & Ht & EY). pose proof o_sW as SW.
  apply N2Z.inj. rewrite N2Z.inj_mod, pow4_S, <- o_Wm. rewrite N2Z.inj_mul. change (Z.of_N 4) with 4%Z. fold W.
  rewrite <- o_Wm in SW. assert (SW2 : s <= 2 * WK ka) by lia. rewrite (N2Z.inj_sub _ _ SW2), N2Z.inj_mul. change (Z.of_N 2) with 2%Z. fold W.
  symmetry. apply (Z.mod_unique _ _ tt); [left; unfold W; lia | rewrite EY; ring].
Qed.
Lemma o_lt : Y < 2 * p4 (S P).
Proof.
  apply N2Z.inj_lt. rewrite N2Z.inj_mul, lin3e21_reg.p4_Zr. unfold P. rewrite (WWZ ka Hk). fold W. change (Z.of_N 2) with 2%Z.
  rewrite o_YZ. destruct o_czE as [HC1 HC2]. destruct o_lW as [Hl HW].
  replace (2 * cz l * W * E)%Z with (2 * (W * (cz l * E)))%Z by ring.
  assert (H : (W * 1 <= W * (cz l * E))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hs : 1 <= s) by (rewrite o_s4; unfold s4; lia). lia.
Qed.
Lemma o_t : NF t /\ length t = Nw /\ Tv t + s = p4 (S Nw).
Proof.
  destruct o_parts as (H1 & H2 & _).
  split; [apply lin3r20_jumpc.NF_lowW|]. split; [apply lowW_length|].
  assert (H4 : (p4 (S Nw) - s) mod 4 = 0).
  { rewrite o_s4, pow4_S. replace (4 * p4 Nw - 4 * s4) with ((p4 Nw - s4) * 4) by (clear;lia). apply N.Div0.mod_mul. }
  destruct (lin3e19_can.dec_val Nw (p4 (S Nw) - s) H4 ltac:(clear;lia)) as [_ ET]. fold t in ET.
  assert (Eh : lin3e19_can.hOf Nw (p4 (S Nw) - s) = 1).
  { unfold lin3e19_can.hOf. rewrite N.div_small; [reflexivity|]. rewrite o_s4 in *. pose proof (lin3e19_can.p4_pos (S Nw)). clear;lia. }
  rewrite Eh in ET. unfold hvO in ET. clear - H2 ET;lia.
Qed.
Lemma o_low : lowW Y m = pC :: repeat lin3k_phi.pA (m - 1 - Nw) ++ t.
Proof.
  destruct o_parts as (H1 & H2 & _). destruct o_t as (Nt & Lt & Tt).
  rewrite <- (lin3r14_win.lowW_mod Y m (S m) ltac:(lia)). rewrite o_modm.
  set (v := pC :: repeat lin3k_phi.pA (m - 1 - Nw) ++ t).
  assert (Lv : length v = m) by (unfold v; cbn [length]; rewrite length_app, repeat_length, Lt; lia).
  assert (Nv : NF v) by (unfold v; constructor; [reflexivity|]; apply NF_app; split; [apply NF_repA | exact Nt]).
  assert (Tvv : Tv ([] ++ v) = 2 * p4 m - s).
  { cbn [app]. unfold v. cbn [Tv tdg]. rewrite length_app, repeat_length, Lt.
    pose proof (Tv_repA (m - 1 - Nw) t) as TR. rewrite Lt in TR.
    replace (S (m - 1 - Nw + Nw)) with m in * by (clear - H1;lia). lia. }
  rewrite <- Tvv. apply lowW_eq; assumption.
Qed.
Lemma o_ok : okW (lowW Y P).
Proof.
  destruct o_parts as (H1 & H2 & H3 & H4). destruct o_t as (Nt & Lt & Tt).
  assert (HmP : (P = (P - m) + m)%nat /\ (S P = 2 * m)%nat).
  { pose proof (Pb_w ka Hk) as EPb. unfold PbK in EPb. fold P m in EPb. clear - EPb;lia. }
  destruct HmP as [HmP HPm].
  destruct (lin3e19_can.lowW_hi (P - m) m Y) as [u Eu]. rewrite <- HmP in Eu. rewrite o_low in Eu.
  pose proof (lin3r20_jumpc.NF_lowW Y P) as NFY. rewrite Eu in NFY |- *.
  assert (Lr : length (repeat lin3k_phi.pA (m - 1 - Nw) ++ t) = (m - 1)%nat) by (rewrite length_app, repeat_length, Lt; clear - H1;lia).
  apply okW_crit.
  - exact (proj1 (proj1 (NF_app _ _) NFY)).
  - cbn [okW]. split; [|exact I]. apply okW_ext.
    + apply NF_app. split; [apply NF_repA | exact Nt].
    + exact H3.
    + rewrite sD_repA, Lt. lia.
  - discriminate.
  - rewrite Lr. replace (S (m - 1)) with m by (clear - H1;lia).
    pose proof (lin3r14_win.sD_NF_bnd _ NFY) as B.
    assert (LL : length (u ++ pC :: repeat lin3k_phi.pA (m - 1 - Nw) ++ t) = P) by (rewrite <- Eu; apply lowW_length). rewrite LL in B.
    assert (M2 : (3 <= m)%nat).
    { pose proof (lK_ge ka Hk). pose proof (Pb_val ka Hk) as EP. unfold PbK in EP. fold P in EP. lia. }
    pose proof (p4_lin m M2). lia.
Qed.
Theorem old_pass : PassOK P (N.to_nat (GK ka i)) (nk P d (GK ka 0) i) (Wk P d (GK ka 0) i).
Proof.
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  assert (Hg : 1 <= GK ka i).
  { apply N2Z.inj_le. rewrite (GKZ ka Hk). destruct o_lW as [Hl HW]. apply Gz_pos; [exact Hl | apply o_E1 | lia | exact HW]. }
  assert (EY : (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N (GK ka i) + (4 * Z.of_nat P + 9))%Z).
  { unfold Y. rewrite (N2Z.inj_sub _ _ o_le). unfold Cn. rewrite Z2N.id by exact o_C0. unfold Cz. rewrite psiO_cells. lia. }
  destruct (pass_num P (GK ka i) Y HP Hg EY o_mod4 o_lt o_ok) as (_ & _ & H).
  unfold nk, Wk, wk, hk, Yk. unfold d. rewrite (gk_GK ka Hk 0 i). cbn [Nat.add]. exact H.
Qed.
End Old.
Definition chk (ka i : nat) : nat * list ps := (nk (P0K ka) (dK ka) (GK ka 0) i, Wk (P0K ka) (dK ka) (GK ka 0) i).
Definition OldOK (ka : nat) : Prop := forall i, (i < i0K ka)%nat -> exists Nw, OldP ka i Nw.
Lemma chk_shift ka a k : (3 <= ka)%nat ->
  (nk (P0K ka) (dK ka) (GK ka a) k, Wk (P0K ka) (dK ka) (GK ka a) k) = chk ka (a + k).
Proof.
  intro Hk. unfold chk, nk, Wk, wk, hk, Yk. rewrite (gk_GK ka Hk a k), (gk_GK ka Hk 0 (a + k)). reflexivity.
Qed.
Lemma resN_app l A : forall B, resN l (A ++ B) = resN (resN l B) A.
Proof. induction A as [|[n W] A IH]; intro B; [reflexivity|]. cbn [app resN]. rewrite IH. reflexivity. Qed.
Lemma map_seq_shift {T} (f : nat -> T) b : forall a, map f (seq a b) = map (fun k => f (a + k)%nat) (seq 0 b).
Proof.
  induction b as [|b IH]; intro a; [reflexivity|]. cbn [seq map]. rewrite Nat.add_0_r. f_equal.
  rewrite (IH (S a)), <- seq_shift, map_map. apply map_ext. intro k. f_equal. lia.
Qed.
Lemma memR_app P c A : forall B R, memR P c (A ++ B) R = memR P c A (memR P c B R).
Proof. induction A as [|g A IH]; intros B R; [reflexivity|]. cbn [app memR]. rewrite IH. reflexivity. Qed.
Theorem old_loop ka : (3 <= ka)%nat -> OldOK ka -> forall l0 R,
  cfgR l0 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2)))
       (memR (P0K ka) 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 0 (i0K ka)))) R) -[tm]->*
  cfgR (resN l0 (map (chk ka) (seq 0 (i0K ka)))) 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) R.
Proof.
  intros Hk HO l0 R.
  assert (HP : (1 <= P0K ka)%nat) by (unfold P0K; lia).
  pose proof (deb_dsweep (P0K ka) (debB_K ka Hk)) as Hd. rewrite (debc_K ka Hk) in Hd.
  pose proof (e16_loop (P0K ka) 4 HP Hd (map (fun i => (N.to_nat (GK ka i), chk ka i)) (rev (seq 0 (i0K ka)))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_rev, in_seq in Hi.
  cbn [fst snd chk]. destruct (HO i ltac:(lia)) as [Nw HN].
  exact (old_pass ka i Nw Hk ltac:(lia) HN).
Qed.
Lemma chunks_join ka nn l0 : (3 <= ka)%nat ->
  resN (resN l0 (map (fun k => (nk (P0K ka) (dK ka) (G0K ka) k, Wk (P0K ka) (dK ka) (G0K ka) k)) (seq 0 (S nn)))) (map (chk ka) (seq 0 (i0K ka)))
  = resN l0 (map (chk ka) (seq 0 (i0K ka + S nn))).
Proof.
  intro Hk. rewrite <- resN_app, seq_app, map_app. cbn [Nat.add]. rewrite (map_seq_shift (chk ka) (S nn) (i0K ka)).
  do 2 f_equal. apply map_ext. intro k. apply chk_shift. exact Hk.
Qed.
End lin3e78_old.

Module lin3e89_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3e16_child lin3e19_land lin3e19_cert.
Local Open Scope N_scope.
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
Local Open Scope N_scope.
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
  pose proof (div2_spec ka) as D.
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
    assert (Hw2 : 1000 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; (first [clear - Hl HW;lia | clear - Ed EgS G0 HP HW Hdiv Hk Hl Hq5 P QM d g gm l w; lia | clear - Ed G0 HG0 HP HW Hdiv Hk Hl P d l w; lia | lia])).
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

Module lin3e196_entry.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3w_episodes lin3d26_debris lin3d26_walk lin3d27_death
 lin3d31_child lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e35_hcr lin3e19_can lin3r20_jumpc lin3d38_level0.
Local Open Scope nat_scope.
Definition fresh ka i := Bk (P0K ka) (dK ka) (GK ka 0) i.
Lemma birth ka i : rnd (snd (lin3e78_old.chk ka i)) = (fresh ka i,false,true).
Proof.
  unfold lin3e78_old.chk, fresh, Bk, Wk. cbn [snd].
  apply rnd_chW; [apply NF_lowW|unfold hk, lin3e19_can.hOf; match goal with |- N.to_nat (1 - ?x)%N <= _ => destruct x as [|[]]; repeat constructor end].
Qed.
Lemma thaw W B l n r : rnd W = (B,false,true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3+n) (chX B) r.
Proof.
  intro H. pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
  rewrite H in T. cbn [app addLast] in T. exact (roundT_sound _ _ _ _ _ l n r T).
Qed.
Definition trainD p r := trainR (dgaps p ++ [6]) r.
Lemma open_gap p r :
  rs (tl0 (fw (dstk (Mdeath (S p) 2)) (repeat Tp 7))) r =
    [S0]^^4 *> [S0]^^(6 * Lp (S p) - 4) *> trainD p r.
Proof.
  pose proof (rs_tl0r (fw (dstk (Mdeath (S p) 2)) (repeat Tp 7)) r
     (startsPO'_fw _ (repeat Tp 7) eq_refl)) as H.
  rewrite Mdeath_cons, fw_dstk_rs, map_S_Mdeath in H.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in H.
  rewrite rs_rep_nil in H. unfold trainD. rewrite trainR_app.
  pose proof (Lp_pos (S p)) as P.
  replace (2 + (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (S (4 + (6 * Lp (S p) - 4))) in H by lia.
  rewrite Mdeath_cons. exact (f_equal (@Streams.tl Sym) (eq_sym H)).
Qed.
Definition atFirst ka i l r :=
  cfgR l (3 + fst (lin3e78_old.chk ka i)) (chX (fresh ka i))
     ([S0]^^(6 * Lp (P0K ka) - 4) *> trainD (P0K ka - 1) r).
Theorem open_chunk ka i l r :
  CHr (resL l (fst (lin3e78_old.chk ka i)) (snd (lin3e78_old.chk ka i)))
    (dstk (Mdeath (P0K ka) 2)) (repeat Tp 7) r -[tm]->+ atFirst ka i l r.
Proof.
  unfold atFirst.
  eapply evstep_progress_trans; [apply chunk_walk; [apply dstk_ge2|reflexivity]|].
  assert (H : 1 <= P0K ka) by (unfold P0K; lia).
  destruct (P0K ka) as [|p]; [lia|].
  rewrite open_gap; replace (S p - 1) with p by lia. apply thaw. apply birth.
Qed.
End lin3e196_entry.

Module lin3e196_balance.
Import Individual62 lin3k_phi lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e36_ar lin3s7_blk lin3e17_any
 lin3e21_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma even_prod w : exists t, 2 * (w*w) + 2*w = 4*t.
Proof.
  destruct (Z.Even_or_Odd w) as [[k E]|[k E]]; subst w.
  - exists (2*k*k+k). ring.
  - exists (2*k*k+3*k+1). ring.
Qed.
Lemma divisible ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  ((Cn (P0K ka) - GK ka i) mod 4 = 0)%N.
Proof.
  intros H I. apply N2Z.inj. rewrite N2Z.inj_mod, (o_YZ ka i H I), (o_sZ ka i H).
  destruct (even_prod (Z.of_N (WK ka))) as [t ->].
  change (Z.of_N 4) with 4. change (Z.of_N 0) with 0. unfold cz.
  set (v := 87 + 30 * (3 * Z.of_N (lK ka) + 1)).
  symmetry. apply (Z.mod_unique _ _ (t - 2*v*Z.of_N (WK ka)*Z.of_N (16 ^ N.of_nat i)
      - (10 * Z.of_N (lK ka) + 21 + v*Z.of_N (Ai i)))).
  - left. lia.
  - unfold v. ring.
Qed.
Lemma normal_E w : NF w -> Ew w = Z.of_N (Tv w).
Proof.
  intros H. induction H as [|x v F _ IH]; [reflexivity|].
  change (edg x * 4 ^ Z.of_nat (S (length v)) + Ew v =
    Z.of_N (tdg x * 4 ^ N.of_nat (S (length v)) + Tv v)).
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, IH.
  destruct x; try discriminate; reflexivity.
Qed.
Definition strength ka i :=
  4 * cz (Z.of_N (lK ka)) * Z.of_N (WK ka) * Z.of_N (16 ^ N.of_nat i) -
  4 * Z.of_N (WK ka) + 2 * Z.of_N (sO ka i) - 8.
Lemma fresh_E ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  length (fresh ka i) = PbK ka /\ Ew (fresh ka i) = strength ka i.
Proof.
  intros H I.
  destruct (chunk_num (P0K ka) (Cn (P0K ka) - GK ka i)
    ltac:(unfold P0K; lia) (divisible ka i H I) (o_lt ka i H I))
    as (_ & F & L & T & _).
  unfold fresh, Bk, wk, hk, Yk. rewrite (gk_GK ka H 0 i). cbn [Nat.add].
  split; [exact L|]. rewrite normal_E by exact F.
  apply (f_equal Z.of_N) in T. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Zr, (WWZ ka H), (o_YZ ka i H I) in T.
  unfold strength. lia.
Qed.
Lemma extra_space ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  4096 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (Pb_val ka H) as B. pose proof (lK_lin ka H) as L.
  unfold i0K in I.
  pose proof (Nat.Div0.mul_div_le ka 2).
  pose proof (W_sz ka H (S i) ltac:(lia)) as E.
  rewrite Nat2N.inj_succ, N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma margin_spec l W E A q s :
  21 <= l -> 1 <= E -> 5*A+1=E -> q=23*l+5 ->
  4096*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  12*q <= 4*cz l*W*E - 4*W + 2*s - 8 /\
  4*cz l*W*E - 4*W + 2*s - 8 + 128*q + 10 <= W*W.
Proof.
  intros Hl He Ha Hq HW Hs. unfold cz in *.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  split; nia.
Qed.
Theorem fresh_bounds ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  12*Z.of_nat (PbK ka) <= strength ka i /\
  strength ka i + 128 * Z.of_nat (PbK ka) + 10 <= 3 * Z.of_nat (Lp (P0K ka)) + 1.
Proof.
  intros H I. rewrite Lp_Z, (WWZ ka H), Z.sub_add. unfold strength.
  apply margin_spec with (A:=Z.of_N (Ai i)); [exact (lZ ka H)|exact (o_E1 ka i H I)|
   exact (o_AE ka i H I)|pose proof (Pb_val ka H); lia|exact (extra_space ka i H I)|exact (o_sZ ka i H)].
Qed.
End lin3e196_balance.
