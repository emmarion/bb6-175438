From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3s7_cells lin3e15_psi lin3e15_cross lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma undig_T1 m : forall k R, undig k (repeat Tp m ++ T1 :: R) =
  match undig 0 R with Some Dg => Some (S (k + m) :: Dg) | None => None end.
Proof.
  induction m as [|m IH]; intros k R.
  - cbn [repeat app undig]. rewrite Nat.add_0_r. reflexivity.
  - cbn [repeat app undig]. rewrite IH. replace (S k + m) with (k + S m) by lia. reflexivity.
Qed.
Lemma undig_enc D : undig 0 (enc D) = Some D.
Proof.
  induction D as [|d D IH]; [reflexivity|]. cbn [enc]. destruct d as [|m].
  - cbn [dt app undig]. rewrite IH. reflexivity.
  - cbn [dt]. rewrite <- app_assoc. cbn [app]. rewrite undig_T1, IH. reflexivity.
Qed.
Lemma prs_dg w : prs (dg w) = Some w.
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [dg]. destruct x; cbn [pdig app prs pof]; rewrite IH; reflexivity. Qed.
Lemma dg_len w : length (dg w) = 2 * length w.
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [dg]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Lemma even_2 n : Nat.even (2 * n) = true.
Proof. rewrite Nat.even_mul. reflexivity. Qed.
Lemma splitH_dg' Hd w : length Hd <= 1 -> splitH (Hd ++ dg w) = Some (Hd, w).
Proof.
  intro HH. unfold splitH. destruct Hd as [|h [|h2 Hd]]; cbn [app length] in *; [| |lia].
  - rewrite dg_len, even_2, prs_dg. reflexivity.
  - rewrite dg_len. replace (S (2 * length w)) with (1 + 2 * length w) by lia. rewrite Nat.even_add, even_2. cbn. rewrite prs_dg. reflexivity.
Qed.
Lemma cand_regP' Hd w T : length Hd <= 1 -> T = tE \/ T = t1 -> cand (regP Hd w) T = Some (Hd, w).
Proof.
  intros HH HT. unfold cand, regP. rewrite undig_enc. cbn [app].
  assert (EL : lo T = None) by (destruct HT as [->| ->]; reflexivity). rewrite EL.
  rewrite !rev_append_rev, !app_nil_r, app_assoc, rev_app_distr. cbn [rev app].
  rewrite rev_append_rev, app_nil_r, rev_involutive. apply splitH_dg'. exact HH.
Qed.
Lemma cand_regP Hd w T : hok Hd = true -> T = tE \/ T = t1 -> cand (regP Hd w) T = Some (Hd, w).
Proof. intro HH. apply cand_regP'. destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn; lia. Qed.
Lemma dg_snoc w x : dg (w ++ [x]) = dg w ++ [phi_ x; plo x].
Proof. rewrite dg_app. cbn [dg]. rewrite app_nil_r, pdig_hl. reflexivity. Qed.
Lemma cand_regV' Hd w : length Hd <= 1 -> w <> [] -> cand (regV Hd w) (vtail w) = Some (Hd, w).
Proof.
  intros HH HW. destruct (snoc_ex w HW) as (u & x & ->). unfold cand, regV, vbody, vtail.
  rewrite undig_enc, removelast_snoc, last_snoc.
  assert (EL : lo (tailOf (plo x)) = Some (plo x)) by (destruct x; reflexivity). rewrite EL.
  rewrite <- !app_assoc. cbn [app]. rewrite <- dg_snoc. apply splitH_dg'. exact HH.
Qed.
Lemma cand_regV Hd w : hok Hd = true -> w <> [] -> cand (regV Hd w) (vtail w) = Some (Hd, w).
Proof. intro HH. apply cand_regV'. destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn; lia. Qed.
Lemma rteq_refl X : rteq X X = true.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [rteq]. rewrite IH. destruct x; reflexivity. Qed.
Lemma teq_refl T : teq T T = true.
Proof. unfold teq. apply Nat.eqb_refl. Qed.
Theorem decode_regP Hd w T : hok Hd = true -> T = tE \/ T = t1 -> okG w -> (1 <= idx w)%N -> decode (regP Hd w) T = Some (Hd, w).
Proof.
  intros HH HT Hw Hi. unfold decode. rewrite (cand_regP Hd w T HH HT). unfold chk.
  rewrite (okI_complete w Hw Hi), HH. assert (EV : isV T = false) by (destruct HT as [->| ->]; reflexivity).
  rewrite EV, rteq_refl. reflexivity.
Qed.
Theorem decode_regV Hd w : hok Hd = true -> w <> [] -> okG w -> (1 <= idx w)%N -> decode (regV Hd w) (vtail w) = Some (Hd, w).
Proof.
  intros HH HW Hw Hi. unfold decode. rewrite (cand_regV Hd w HH HW). unfold chk.
  rewrite (okI_complete w Hw Hi), HH, vtail_V, rteq_refl, teq_refl. destruct w; [congruence|reflexivity].
Qed.
Theorem stop_regP Hd w T : hok Hd = true -> T = tE \/ T = t1 -> (stop (regP Hd w) T = true <-> okG w /\ (1 <= idx w)%N).
Proof.
  intros HH HT. unfold stop. split.
  - destruct (decode (regP Hd w) T) as [[Hd' Z]|] eqn:E; [|discriminate]. intros _.
    pose proof E as E2. unfold decode in E2. rewrite (cand_regP Hd w T HH HT) in E2.
    destruct (chk (regP Hd w) T Hd w); [|discriminate]. injection E2 as <- <-.
    destruct (decode_ok _ _ _ _ E) as (A & B & _). split; assumption.
  - intros [A B]. rewrite (decode_regP Hd w T HH HT A B). reflexivity.
Qed.
Theorem stop_regV Hd w : hok Hd = true -> w <> [] -> (stop (regV Hd w) (vtail w) = true <-> okG w /\ (1 <= idx w)%N).
Proof.
  intros HH HW. unfold stop. split.
  - destruct (decode (regV Hd w) (vtail w)) as [[Hd' Z]|] eqn:E; [|discriminate]. intros _.
    pose proof E as E2. unfold decode in E2. rewrite (cand_regV Hd w HH HW) in E2.
    destruct (chk (regV Hd w) (vtail w) Hd w); [|discriminate]. injection E2 as <- <-.
    destruct (decode_ok _ _ _ _ E) as (A & B & _). split; assumption.
  - intros [A B]. rewrite (decode_regV Hd w HH HW A B). reflexivity.
Qed.
Definition okGb (w : list ps) : bool := match okGS w with Some _ => true | None => false end.
Lemma okGb_ok w : okGb w = true <-> okG w.
Proof.
  unfold okGb. split.
  - destruct (okGS w) as [[l sl]|] eqn:E; [|discriminate]. intros _. exact (proj1 (okGS_ok w l sl E)).
  - intro H. destruct (okGS_complete w H) as (l & sl & E). rewrite E. reflexivity.
Qed.
Fixpoint tnorm (f : nat) (w : list ps) : nat :=
  if okGb w then O else match f with O => O | S f' => S (tnorm f' (rw w)) end.
Lemma tnorm_le f : forall w, tnorm f w <= f.
Proof. induction f as [|f IH]; intro w; cbn [tnorm]; destruct (okGb w); try lia. specialize (IH (rw w)). lia. Qed.
Lemma tnorm_first f : forall w n, n <= f -> okG (itw n w) ->
  tnorm f w <= n /\ okG (itw (tnorm f w) w) /\ forall i, i < tnorm f w -> ~ okG (itw i w).
Proof.
  induction f as [|f IH]; intros w n Hn Hok; cbn [tnorm]; destruct (okGb w) eqn:EB.
  - split; [lia|]. split; [apply okGb_ok; exact EB|]. intros i Hi. lia.
  - assert (n = 0) by lia. subst n. cbn [itw] in Hok. apply okGb_ok in Hok. congruence.
  - split; [lia|]. split; [apply okGb_ok; exact EB|]. intros i Hi. lia.
  - destruct n as [|n]; [cbn [itw] in Hok; apply okGb_ok in Hok; congruence|]. cbn [itw] in Hok.
    destruct (IH (rw w) n ltac:(lia) Hok) as (A & B & C). split; [lia|]. split; [exact B|].
    intros [|i] Hi; cbn [itw]; [intro H; apply okGb_ok in H; congruence|]. apply C. lia.
Qed.
Lemma tnorm_3 w f : 3 * length w <= f ->
  tnorm f w <= 3 * length w /\ tnorm f w <= 2 * length w + N.to_nat (nfrz w) /\ okG (itw (tnorm f w) w) /\
  forall i, i < tnorm f w -> ~ okG (itw i w).
Proof.
  intro Hf. destruct (reachG w) as (n & H1 & H2 & H3). destruct (tnorm_first f w n ltac:(lia) H3) as (A & B & C).
  split; [lia|]. split; [lia|]. split; assumption.
Qed.
Lemma tnorm_fuel w f g : 3 * length w <= f -> 3 * length w <= g -> tnorm f w = tnorm g w.
Proof.
  intros Hf Hg. destruct (tnorm_3 w f Hf) as (_ & _ & B & C). destruct (tnorm_3 w g Hg) as (_ & _ & B' & C').
  destruct (Nat.lt_trichotomy (tnorm f w) (tnorm g w)) as [H|[H|H]]; [exfalso; exact (C' _ H B)|exact H|exfalso; exact (C _ H B')].
Qed.
Lemma idx_pos w : okG w -> w <> [] -> (0 <= Ew w)%Z -> (1 <= idx w)%N.
Proof.
  intros Hw Hne H0. destruct (okG_blk w Hw) as (Hf & _ & _). pose proof (idx3 w Hf) as E. rewrite Ew_Ev in E.
  destruct w; [congruence|]. cbn [length] in E. lia.
Qed.
Lemma ne_len' (w w' : list ps) : w <> [] -> length w' = length w -> w' <> [].
Proof. intros H L E. subst w'. destruct w; [congruence|discriminate]. Qed.
Lemma mpost_stop stop f Y T j c : stop Y T = true -> mpost stop f Y T j c = Some (Y, T, j, c).
Proof. intro H. destruct f; cbn [mpost]; rewrite H; reflexivity. Qed.
Lemma mpost_P_gen Hd T : hok Hd = true -> T = tE \/ T = t1 ->
  forall f w j c, w <> [] -> (4 * Z.of_nat (tnorm f w) <= Ew w)%Z -> okG (itw (tnorm f w) w) ->
  exists ck, mpost stop f (regP Hd w) T j c = Some (regP Hd (itw (tnorm f w) w), T, tnorm f w + j, ck + c) /\
             (Z.of_nat ck = Ew w - Ew (itw (tnorm f w) w))%Z /\ ck <= 4 * tnorm f w.
Proof.
  intros HH HT. induction f as [|f IH]; intros w j c Hne HE Hok; cbn [tnorm] in *; destruct (okGb w) eqn:EB.
  - cbn [itw] in *. exists O. rewrite mpost_stop; [split; [reflexivity|lia]|].
    apply stop_regP; try assumption. split; [exact Hok|]. apply idx_pos; first [assumption|lia].
  - cbn [itw] in Hok. apply okGb_ok in Hok. congruence.
  - cbn [itw] in *. exists O. rewrite mpost_stop; [split; [reflexivity|lia]|].
    apply stop_regP; try assumption. split; [exact Hok|]. apply idx_pos; first [assumption|lia].
  - cbn [itw] in *. cbn [mpost].
    assert (ES : stop (regP Hd w) T = false).
    { destruct (stop (regP Hd w) T) eqn:ES; [|reflexivity]. apply (stop_regP Hd w T HH HT) in ES. destruct ES as [A _].
      apply okGb_ok in A. congruence. }
    rewrite ES. pose proof (bridge Hd w T (hok_le Hd HH) HT) as HB. unfold rw in *.
    destruct (rnd w) as [[w1 c1] e] eqn:E. cbn [fst] in *.
    destruct (rnd_law w w1 c1 e E) as (L & EE & _).
    assert (Ec := no_carry w w1 c1 e Hne ltac:(lia) E). subst c1. cbn [addLast b2z] in *.
    unfold regP. cbn [app]. rewrite HB.
    destruct (IH w1 (S j) ((if e then 4 else 0) + c) (ne_len' w w1 Hne L)) as (ck & EM & EK & LK).
    { destruct e; cbn [b2z] in EE; lia. } { exact Hok. }
    exists (ck + (if e then 4 else 0)). unfold regP in EM. cbn [app] in EM |- *. rewrite EM.
    split; [f_equal; f_equal; [f_equal; lia|destruct e; lia]|]. destruct e; cbn [b2z] in EE; lia.
Qed.
Theorem mpost_P Hd T w f j c : hok Hd = true -> T = tE \/ T = t1 -> w <> [] -> (12 * Z.of_nat (length w) <= Ew w)%Z ->
  3 * length w <= f ->
  let k := tnorm (3 * length w) w in let Z := itw k w in
  exists ck, mpost stop f (regP Hd w) T j c = Some (regP Hd Z, T, k + j, ck + c) /\
             decode (regP Hd Z) T = Some (Hd, Z) /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length w /\
             (Ew Z = Ew w - Z.of_nat ck)%Z /\ ck <= 4 * k /\ k <= 3 * length w /\ k <= 2 * length w + N.to_nat (nfrz w) /\
             (forall i, i < k -> ~ okG (itw i w)).
Proof.
  intros HH HT Hne HE Hf k Z. unfold Z, k. rewrite (tnorm_fuel w (3 * length w) f (le_n _) Hf).
  destruct (tnorm_3 w f Hf) as (A & A2 & B & C).
  destruct (mpost_P_gen Hd T HH HT f w j c Hne ltac:(lia) B) as (ck & EM & EK & LK).
  exists ck. split; [exact EM|].
  assert (HZne : itw (tnorm f w) w <> []) by (apply (ne_len' w); [exact Hne|apply itw_length]).
  assert (HI : (1 <= idx (itw (tnorm f w) w))%N) by (apply idx_pos; try assumption; lia).
  split; [apply decode_regP; assumption|]. split; [exact B|]. split; [exact HI|]. split; [apply itw_length|].
  split; [lia|]. split; [exact LK|]. split; [exact A|]. split; [exact A2|exact C].
Qed.
Lemma roundV Hd w : hok Hd = true -> w <> [] -> (0 <= Ew w)%Z ->
  roundT (regV Hd w) (vtail w) = Some (regV Hd (rw w), vtail (rw w), if snd (rnd w) then 4 else 0) /\
  Ew (rw w) = (Ew w - 4 * b2z (snd (rnd w)))%Z.
Proof.
  intros HH Hne H0. destruct (snoc_ex w Hne) as (u & x & Ew0).
  destruct (bridgeV Hd u x (hok_le Hd HH)) as [cells HB]. rewrite <- Ew0 in HB. unfold rw.
  destruct (rnd w) as [[w1 c1] e] eqn:E. cbn [fst snd].
  destruct (rnd_law w w1 c1 e E) as (L & EE & _).
  assert (Ec := no_carry w w1 c1 e Hne H0 E). subst c1. cbn [b2z] in EE.
  change (enc (vbodyc false Hd w1)) with (regV Hd w1) in HB. change (enc (vbody Hd w)) with (regV Hd w) in HB.
  pose proof (Wt_round _ _ _ _ _ HB) as HW.
  pose proof (Wt_regV Hd w HH Hne) as W0. pose proof (Wt_regV Hd w1 HH (ne_len' w w1 Hne L)) as W1.
  unfold Eh in W0, W1. rewrite L in W1.
  assert (EC : Z.of_nat cells = (4 * b2z e)%Z) by lia.
  split; [|lia]. rewrite HB. repeat f_equal. destruct e; cbn [b2z] in EC; lia.
Qed.
Lemma mpost_V_gen Hd : hok Hd = true ->
  forall f w j c, w <> [] -> (4 * Z.of_nat (tnorm f w) <= Ew w)%Z -> okG (itw (tnorm f w) w) ->
  exists ck, mpost stop f (regV Hd w) (vtail w) j c =
               Some (regV Hd (itw (tnorm f w) w), vtail (itw (tnorm f w) w), tnorm f w + j, ck + c) /\
             (Z.of_nat ck = Ew w - Ew (itw (tnorm f w) w))%Z /\ ck <= 4 * tnorm f w.
Proof.
  intros HH. induction f as [|f IH]; intros w j c Hne HE Hok; cbn [tnorm] in *; destruct (okGb w) eqn:EB.
  - cbn [itw] in *. exists O. rewrite mpost_stop; [split; [reflexivity|lia]|].
    apply stop_regV; try assumption. split; [exact Hok|]. apply idx_pos; first [assumption|lia].
  - cbn [itw] in Hok. apply okGb_ok in Hok. congruence.
  - cbn [itw] in *. exists O. rewrite mpost_stop; [split; [reflexivity|lia]|].
    apply stop_regV; try assumption. split; [exact Hok|]. apply idx_pos; first [assumption|lia].
  - cbn [itw] in *. cbn [mpost].
    assert (ES : stop (regV Hd w) (vtail w) = false).
    { destruct (stop (regV Hd w) (vtail w)) eqn:ES; [|reflexivity]. apply (stop_regV Hd w HH Hne) in ES. destruct ES as [A _].
      apply okGb_ok in A. congruence. }
    rewrite ES. destruct (roundV Hd w HH Hne ltac:(lia)) as [HR EE]. rewrite HR.
    assert (L : length (rw w) = length w) by apply rw_length.
    destruct (IH (rw w) (S j) ((if snd (rnd w) then 4 else 0) + c) (ne_len' w _ Hne L)) as (ck & EM & EK & LK).
    { destruct (snd (rnd w)); cbn [b2z] in EE; lia. } { exact Hok. }
    exists (ck + (if snd (rnd w) then 4 else 0)). rewrite EM.
    split; [f_equal; f_equal; [f_equal; lia|destruct (snd (rnd w)); lia]|]. destruct (snd (rnd w)); cbn [b2z] in EE; lia.
Qed.
Theorem mpost_V Hd w f j c : hok Hd = true -> w <> [] -> (12 * Z.of_nat (length w) <= Ew w)%Z ->
  3 * length w <= f ->
  let k := tnorm (3 * length w) w in let Z := itw k w in
  exists ck, mpost stop f (regV Hd w) (vtail w) j c = Some (regV Hd Z, vtail Z, k + j, ck + c) /\
             decode (regV Hd Z) (vtail Z) = Some (Hd, Z) /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length w /\
             (Ew Z = Ew w - Z.of_nat ck)%Z /\ ck <= 4 * k /\ k <= 3 * length w /\ k <= 2 * length w + N.to_nat (nfrz w) /\
             (forall i, i < k -> ~ okG (itw i w)).
Proof.
  intros HH Hne HE Hf k Z. unfold Z, k. rewrite (tnorm_fuel w (3 * length w) f (le_n _) Hf).
  destruct (tnorm_3 w f Hf) as (A & A2 & B & C).
  destruct (mpost_V_gen Hd HH f w j c Hne ltac:(lia) B) as (ck & EM & EK & LK).
  exists ck. split; [exact EM|].
  assert (HZne : itw (tnorm f w) w <> []) by (apply (ne_len' w); [exact Hne|apply itw_length]).
  assert (HI : (1 <= idx (itw (tnorm f w) w))%N) by (apply idx_pos; try assumption; lia).
  split; [apply decode_regV; assumption|]. split; [exact B|]. split; [exact HI|]. split; [apply itw_length|].
  split; [lia|]. split; [exact LK|]. split; [exact A|]. split; [exact A2|exact C].
Qed.
