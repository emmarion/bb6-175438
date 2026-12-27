(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e19_to_e21_chk r13_to_s11_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e21_reg.
Import lin3s7_blk lin3e0_fastphi lin3e19_can lin3e21_pass lin3e21_res lin3e21_chk.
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
  - exact (regL_nth P d G0 n kc (S r) HR k ltac:((clear - Hk Hkr; lia)) ltac:((clear - A2 A3 A4 HG0 HP Hdiv Hk Hkr Hm; lia))).
  - pose proof (regL_nth P d G0 n kc (S r) HR r ltac:(lia) HF) as Rr.
    assert (Hkn : (k <= n)%nat) by (clear - A2 A3 A4 HG0 HP Hdiv Hk Hkr Hm; lia).
    pose proof (reg_family P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin r w t0 cT m1 X0 s HF A5 A4 E0 A2 A1 k ltac:(lia) Hkn) as EF.
    destruct (Vk_facts P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hkn) as (_ & _ & _ & _ & S1).
    destruct (Vk_facts P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin r HF) as (_ & _ & _ & _ & S2).
    unfold regG in Rr |- *. fold (Yk P d G0 k). fold (Vk P d G0 k). fold (Yk P d G0 r) in Rr. fold (Vk P d G0 r) in Rr.
    rewrite <- S1, EF, S2. exact Rr.
Qed.
End lin3e21_reg.

Module lin3e36_cells.
Import lin3e19_can lin3e21_reg.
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
