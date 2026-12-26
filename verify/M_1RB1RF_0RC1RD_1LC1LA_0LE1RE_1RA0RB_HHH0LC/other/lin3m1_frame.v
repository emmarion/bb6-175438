From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_round lin3t_round lin3b1_jump lin3b2_sim.
From Coq Require Import List Arith Lia ZArith Streams.
Import ListNotations.
Definition rd (t : tape) (z : Z) : Sym :=
  match t with (l, s, r) =>
    if Z.ltb 0 z then Str_nth (Z.to_nat (z - 1)) r
    else if Z.ltb z 0 then Str_nth (Z.to_nat (- z - 1)) l else s end.
Lemma Str_nth_S {A} n (a : A) s : Str_nth (S n) (Cons a s) = Str_nth n s.
Proof. reflexivity. Qed.
Lemma Str_nth_tl_S {A} n (s : Stream A) : Str_nth (S n) s = Str_nth n (tl s).
Proof. destruct s. reflexivity. Qed.
Lemma rd_step tm c c' : c -[tm]-> c' ->
  exists d, (d = 1 \/ d = -1)%Z /\ forall z, z <> 0%Z -> rd (snd c') (z - d) = rd (snd c) z.
Proof.
  intro H. destruct H as [q q' s s' l r Ht | q q' s s' l r Ht].
  - exists (-1)%Z. split; [right; reflexivity|]. intros z Hz. cbn [snd move_left rd].
    destruct (Z.ltb_spec 0 z) as [H1|H1].
    + rewrite (proj2 (Z.ltb_lt 0 (z - -1))) by lia.
      replace (Z.to_nat (z - -1 - 1)) with (S (Z.to_nat (z - 1))) by lia. apply Str_nth_S.
    + destruct (Z.ltb_spec z 0) as [H2|H2]; [|lia].
      destruct (Z.eq_dec z (-1)) as [->|E].
      * cbn. reflexivity.
      * rewrite (proj2 (Z.ltb_ge 0 (z - -1))) by lia. rewrite (proj2 (Z.ltb_lt (z - -1) 0)) by lia.
        replace (Z.to_nat (- z - 1)) with (S (Z.to_nat (- (z - -1) - 1))) by lia.
        rewrite Str_nth_tl_S. reflexivity.
  - exists 1%Z. split; [left; reflexivity|]. intros z Hz. cbn [snd move_right rd].
    destruct (Z.ltb_spec 0 z) as [H1|H1].
    + destruct (Z.eq_dec z 1) as [->|E].
      * cbn. reflexivity.
      * rewrite (proj2 (Z.ltb_lt 0 (z - 1))) by lia.
        replace (Z.to_nat (z - 1)) with (S (Z.to_nat (z - 1 - 1))) by lia.
        rewrite Str_nth_tl_S. reflexivity.
    + destruct (Z.ltb_spec z 0) as [H2|H2]; [|lia].
      rewrite (proj2 (Z.ltb_ge 0 (z - 1))) by lia. rewrite (proj2 (Z.ltb_lt (z - 1) 0)) by lia.
      replace (Z.to_nat (- (z - 1) - 1)) with (S (Z.to_nat (- z - 1))) by lia. apply Str_nth_S.
Qed.
Lemma rd_far tm n c c' : c -[tm]->> n / c' ->
  exists D, (Z.abs D <= Z.of_nat n)%Z /\
    forall z, (Z.of_nat n <= Z.abs z)%Z -> rd (snd c') (z - D) = rd (snd c) z.
Proof.
  induction 1 as [c | n c c1 c' Hs Hm IH].
  - exists 0%Z. split; [lia|]. intros z _. f_equal. lia.
  - destruct (rd_step _ _ _ Hs) as (d & Hd & Hstep). destruct IH as (D & HD & Hfar).
    exists (d + D)%Z. split; [lia|]. intros z Hz.
    replace (z - (d + D))%Z with ((z - d) - D)%Z by lia.
    rewrite Hfar by lia. apply Hstep. lia.
Qed.
Definition aper (s : side) : Prop :=
  forall k J, 0 < k -> exists j, J <= j /\ Str_nth j s <> Str_nth (j + k) s.
Lemma per_zero s (kz : Z) J : aper s ->
  (forall j, J <= j -> (0 <= Z.of_nat j + kz)%Z -> Str_nth j s = Str_nth (Z.to_nat (Z.of_nat j + kz)) s) ->
  kz = 0%Z.
Proof.
  intros Ha H. destruct (Z.lt_trichotomy kz 0) as [Hn|[E|Hp]]; [|exact E|].
  - exfalso. set (k := Z.to_nat (- kz)).
    destruct (Ha k (J + k) ltac:(unfold k; lia)) as (j & Hj & Hne). apply Hne.
    rewrite (H (j + k)) by (unfold k in *; lia). f_equal. unfold k in *. lia.
  - exfalso. set (k := Z.to_nat kz).
    destruct (Ha k J ltac:(unfold k; lia)) as (j & Hj & Hne). apply Hne.
    rewrite (H j) by lia. f_equal. unfold k. lia.
Qed.
Lemma Str_nth_app (A : list Sym) (s : side) i : length A <= i -> Str_nth i (A *> s) = Str_nth (i - length A) s.
Proof.
  revert i. induction A as [|a A IH]; intros i Hi.
  - cbn. rewrite Nat.sub_0_r. reflexivity.
  - destruct i as [|i]; [cbn in Hi; lia|]. cbn [Str_app]. rewrite Str_nth_S. cbn [length] in Hi |- *.
    apply IH. lia.
Qed.
Theorem frame_rigid_n tm n q q' (A B A' B' : list Sym) h h' l r : aper l -> aper r ->
  (q, (A *> l, h, B *> r)) -[tm]->> n / (q', (A' *> l, h', B' *> r)) ->
  length A + length B = length A' + length B'.
Proof.
  intros Hl Hr Hrun. destruct (rd_far _ _ _ _ Hrun) as (D & HD & Hfar). cbn [snd] in Hfar.
  assert (ER : (Z.of_nat (length B) - D - Z.of_nat (length B') = 0)%Z).
  { apply (per_zero r _ n Hr). intros j Hj Hk.
    pose proof (Hfar (Z.of_nat (j + 1 + length B)) ltac:(lia)) as E. cbn [rd] in E.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (j + 1 + length B)))) in E by lia.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (j + 1 + length B) - D))) in E by lia.
    rewrite !Str_nth_app in E by lia.
    replace (Z.to_nat (Z.of_nat (j + 1 + length B) - 1) - length B) with j in E by lia.
    rewrite <- E. f_equal. lia. }
  assert (EL : (Z.of_nat (length A) + D - Z.of_nat (length A') = 0)%Z).
  { apply (per_zero l _ n Hl). intros j Hj Hk.
    pose proof (Hfar (- Z.of_nat (j + 1 + length A))%Z ltac:(lia)) as E. cbn [rd] in E.
    rewrite (proj2 (Z.ltb_ge 0 (- Z.of_nat (j + 1 + length A))%Z)) in E by lia.
    rewrite (proj2 (Z.ltb_lt (- Z.of_nat (j + 1 + length A))%Z 0)) in E by lia.
    rewrite (proj2 (Z.ltb_ge 0 (- Z.of_nat (j + 1 + length A) - D)%Z)) in E by lia.
    rewrite (proj2 (Z.ltb_lt (- Z.of_nat (j + 1 + length A) - D)%Z 0)) in E by lia.
    rewrite !Str_nth_app in E by lia.
    replace (Z.to_nat (- - Z.of_nat (j + 1 + length A) - 1) - length A) with j in E by lia.
    rewrite <- E. f_equal. lia. }
  lia.
Qed.
Theorem frame_rigid tm q q' (A B A' B' : list Sym) h h' l r : aper l -> aper r ->
  (q, (A *> l, h, B *> r)) -[tm]->* (q', (A' *> l, h', B' *> r)) ->
  length A + length B = length A' + length B'.
Proof.
  intros Hl Hr H. destruct (with_counter H) as [n Hn]. exact (frame_rigid_n tm n _ _ _ _ _ _ _ _ _ _ Hl Hr Hn).
Qed.
Definition ispow2 (i : nat) : bool := Nat.eqb i (2 ^ Nat.log2 i).
Definition apf (i : nat) : Sym := if ispow2 i then S1 else S0.
CoFixpoint apFrom (i : nat) : side := Cons (apf i) (apFrom (S i)).
Definition apS : side := apFrom 1.
Lemma apFrom_nth j : forall i, Str_nth j (apFrom i) = apf (i + j).
Proof.
  induction j as [|j IH]; intro i.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Str_nth_tl_S. change (tl (apFrom i)) with (apFrom (S i)). rewrite IH. f_equal. lia.
Qed.
Lemma ispow2_pow m : ispow2 (2 ^ m) = true.
Proof. unfold ispow2. rewrite Nat.log2_pow2 by lia. apply Nat.eqb_refl. Qed.
Lemma ispow2_between m x : 2 ^ m < x < 2 ^ S m -> ispow2 x = false.
Proof.
  intro H. unfold ispow2. rewrite (Nat.log2_unique x m) by (cbn [Nat.pow] in *; lia).
  apply Nat.eqb_neq. lia.
Qed.
Lemma pow2_ge m : m < 2 ^ m.
Proof. induction m as [|m IH]; cbn [Nat.pow]; lia. Qed.
Theorem aper_apS : aper apS.
Proof.
  intros k J Hk. set (m := J + k). exists (2 ^ m - 1). pose proof (pow2_ge m) as Hm.
  assert (Hpk : 2 ^ m < 2 ^ m + k < 2 ^ S m) by (cbn [Nat.pow]; unfold m in *; lia).
  split; [unfold m in *; lia|].
  unfold apS. rewrite !apFrom_nth. unfold apf.
  replace (1 + (2 ^ m - 1)) with (2 ^ m) by lia. rewrite ispow2_pow.
  replace (1 + (2 ^ m - 1 + k)) with (2 ^ m + k) by lia. rewrite (ispow2_between m) by exact Hpk.
  discriminate.
Qed.
Theorem uniform_width tm q q' (A B A' B' : list Sym) h h' :
  (forall l r, (q, (A *> l, h, B *> r)) -[tm]->* (q', (A' *> l, h', B' *> r))) ->
  length A + length B = length A' + length B'.
Proof. intro H. apply (frame_rigid tm q q' A B A' B' h h' apS apS aper_apS aper_apS (H apS apS)). Qed.
Fixpoint lsw (K : list nat) : list Sym := match K with [] => [] | t :: K' => [S0] ++ [S1]^^t ++ lsw K' end.
Fixpoint Lc (K : list nat) : nat := match K with [] => 0 | t :: K' => S (t + Lc K') end.
Lemma lpow_len1 (n : nat) : length ([S1]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma lpow_len0 (n : nat) : length ([S0]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma ls_lsw l K : ls l K = lsw K *> l.
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [ls lsw]. rewrite !Str_app_assoc, IH. reflexivity. Qed.
Lemma len_lsw K : length (lsw K) = Lc K.
Proof.
  induction K as [|t K IH]; [reflexivity|].
  cbn [lsw Lc]. rewrite <- IH. cbn [app length]. rewrite length_app, lpow_len1. reflexivity.
Qed.
Lemma cfgR_ls l0 K n X w r :
  cfgR (ls l0 K) n X (w *> r) = (C, ((([S0;S0] ++ [S1]^^n) ++ lsw K) *> l0, S1, ([S0] ++ flat X ++ w) *> r)).
Proof.
  rewrite cfgR_eq. unfold base. rewrite ls_lsw. rewrite !Str_app_assoc. reflexivity.
Qed.
Theorem cfgR_width tm K K' n n' X X' (w w' : list Sym) :
  (forall l0 r, cfgR (ls l0 K) n X (w *> r) -[tm]->* cfgR (ls l0 K') n' X' (w' *> r)) ->
  Lc K + n + length (flat X) + length w = Lc K' + n' + length (flat X') + length w'.
Proof.
  intro H.
  assert (H' : forall l r, (C, ((([S0;S0] ++ [S1]^^n) ++ lsw K) *> l, S1, ([S0] ++ flat X ++ w) *> r)) -[tm]->*
                           (C, ((([S0;S0] ++ [S1]^^n') ++ lsw K') *> l, S1, ([S0] ++ flat X' ++ w') *> r))).
  { intros l r. rewrite <- !cfgR_ls. apply H. }
  pose proof (uniform_width tm C C _ _ _ _ S1 S1 H') as E.
  rewrite !length_app, !lpow_len1, !len_lsw in E. cbn [length] in E. lia.
Qed.
Theorem cfgR_width_p tm K K' n n' X X' (w w' : list Sym) :
  (forall l0 r, cfgR (ls l0 K) n X (w *> r) -[tm]->+ cfgR (ls l0 K') n' X' (w' *> r)) ->
  Lc K + n + length (flat X) + length w = Lc K' + n' + length (flat X') + length w'.
Proof. intro H. apply cfgR_width with tm. intros l0 r. apply progress_evstep, H. Qed.
