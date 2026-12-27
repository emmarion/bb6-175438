(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d40_to_r20_jumpc e12_to_e17_bval e48_to_e88_norm e82_to_e90_run e90_dig_to_inv.
From L3 Require lin3e82_word lin3e86_obj.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e88_dec.
Import lin3r_round lin3t_round lin3k_phi lin3s7_cells lin3e15_psi lin3e15_cross lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm.
Local Open Scope nat_scope.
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
End lin3e88_dec.

Module lin3e86_ogo.
Import lin3r_round lin3t_round lin3c3_marker lin3e86_obj.
Definition oid (g : nat) (o : eobj) : option (list rt * tailT) :=
  match o with
  | ODd => Some (dgt g ++ [T0; T0; T0], t011)
  | ODb => Some (dgt g ++ [T0; T1; T0], t1)
  | _ => None
  end.
Lemma oid_ident X g o Z T' l n r : oid g o = Some (Z, T') ->
  cfgR l n X (tc tE *> [S0]^^g *> ocells o *> r) = cfgR l n (X ++ Z) (tc T' *> r).
Proof.
  intro H. destruct o; try discriminate; cbn [oid] in H; inversion H; subst; unfold cfgR, CHr; rewrite !rs_app, rs_dgt; reflexivity.
Qed.
End lin3e86_ogo.

Module lin3e88_pure.
Import lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e86_ogo lin3e88_norm
 lin3e88_dec.
Local Open Scope nat_scope.
Definition pg (g : nat) : option ps := match g with 0 => Some pC | 1 => Some pD | 2 => Some pDp | _ => None end.
Definition pureC (v : bool) (T : tailT) (g : nat) : option ps :=
  if v then match g with 0 => Some pC | _ => None end
  else match T with tE => pg g | t1 => match g with 0 => Some pC | _ => None end | _ => None end.
Definition ckW (W Z : list ps) : nat := Z.to_nat (Ew W - Ew Z).
Lemma mpost_R v T Hd W f j c : hok Hd = true -> inOK v T W -> W <> [] -> (12 * Z.of_nat (length W) <= Ew W)%Z ->
  3 * length W <= f ->
  let k := tnorm (3 * length W) W in let Z := itw k W in
  mpost stop f (rin v Hd W) (tin v T W) j c = Some (rin v Hd Z, tin v T Z, k + j, ckW W Z + c) /\
  decode (rin v Hd Z) (tin v T Z) = Some (Hd, Z) /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\
  (Ew Z = Ew W - Z.of_nat (ckW W Z))%Z /\ ckW W Z <= 4 * k /\ k <= 3 * length W /\
  (forall i, i < k -> ~ okG (itw i W)).
Proof.
  intros HH HI Hne HE Hf k Z. unfold ckW. destruct v; cbn [rin tin inOK] in *.
  - destruct (mpost_V Hd W f j c HH Hne HE Hf) as (ck & A & B & C & D & E & F & G & H & _ & I). fold k in A, B, C, D, E, F, G, H, I. fold Z in A, B, C, D, E, F.
    replace (Z.to_nat (Ew W - Ew Z)) with ck by lia. repeat split; try assumption; lia.
  - destruct (mpost_P Hd T W f j c HH HI Hne HE Hf) as (ck & A & B & C & D & E & F & G & H & _ & I). fold k in A, B, C, D, E, F, G, H, I. fold Z in A, B, C, D, E, F.
    replace (Z.to_nat (Ew W - Ew Z)) with ck by lia. repeat split; try assumption; lia.
Qed.
Lemma mabs_pure v T Hd X g x : pureC v T g = Some x -> inOK v T X ->
  mabs (rin v Hd X) (tin v T X) g = Some (rin v Hd (X ++ [x]), tin v T (X ++ [x]), 0, 0).
Proof.
  intros HP HI. unfold mabs. destruct v; cbn [rin tin inOK pureC] in *.
  - destruct g; [|discriminate]. injection HP as <-. destruct (snoc_ex X HI) as (u & y & ->).
    unfold vtail, regV, vbody. rewrite !removelast_snoc, !last_snoc, dg_snoc.
    destruct y; cbn [plo tailOf idw phi_]; rewrite <- ?app_assoc; cbn [enc]; rewrite ?enc_app; cbn [enc dt repeat app];
      rewrite <- ?app_assoc; cbn [app]; reflexivity.
  - destruct HI as [->| ->]; cbn [pureC] in HP.
    + cbn [idw]. destruct g as [|[|[|g]]]; cbn [pg] in HP; try discriminate; injection HP as <-;
        unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt dgt repeat app]; rewrite <- !app_assoc; reflexivity.
    + destruct g; [|discriminate]. injection HP as <-. cbn [idw].
      unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt dgt repeat app]; rewrite <- !app_assoc; reflexivity.
Qed.
Lemma snoc_ne (X : list ps) x : X ++ [x] <> [].
Proof. intro E. apply app_eq_nil in E. destruct E; discriminate. Qed.
Definition pureO (o : eobj) (g : nat) : option (list ps * bool) :=
  match o, pg g with
  | ODd, Some x => Some ([x; pC; pD], true)
  | ODb, Some x => Some ([x; pD], false)
  | _, _ => None
  end.
Lemma snoc3 (X : list ps) a b c : X ++ [a; b; c] = (X ++ [a; b]) ++ [c].
Proof. rewrite <- app_assoc. reflexivity. Qed.
Lemma oid_pure Hd X g o S vo : pureO o g = Some (S, vo) ->
  exists Zr T', oid g o = Some (Zr, T') /\ regP Hd X ++ Zr = rin vo Hd (X ++ S) /\ T' = tin vo t1 (X ++ S) /\ S <> [].
Proof.
  unfold pureO. intro H. destruct o; try discriminate; destruct g as [|[|[|g]]]; cbn [pg] in H; try discriminate;
    injection H as <- <-; cbn [oid rin tin]; eexists; eexists; (split; [reflexivity|]); (split; [|split; [|discriminate]]).
  all: try reflexivity.
  all: try (unfold regP; rewrite dg_app, <- ?app_assoc, ?enc_app; cbn [dg pdig enc dt dgt repeat app]; rewrite <- ?app_assoc; reflexivity).
  all: rewrite snoc3; unfold regP, regV, vbody, vtail;
            rewrite ?removelast_snoc, ?last_snoc; try reflexivity; rewrite dg_app, <- ?app_assoc; cbn [enc]; rewrite ?enc_app;
            cbn [dg pdig phi_ plo tailOf enc dt dgt repeat app]; rewrite <- ?app_assoc; cbn [app]. all: try reflexivity.
Qed.
Lemma cellsW_le w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
End lin3e88_pure.

Module lin3e88_law.
Import lin3r_rules lin3t_round lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure.
Local Open Scope nat_scope.
Theorem norm_run v T Hd W l n r : hok Hd = true -> inOK v T W -> W <> [] -> (12 * Z.of_nat (length W) <= Ew W)%Z ->
  let k := tnorm (3 * length W) W in let Z := itw k W in
  cfgR l n (rin v Hd W) (tc (tin v T W) *> [S0]^^(ckW W Z) *> r) -[tm]->* cfgR l (3 * k + n) (rin v Hd Z) (tc (tin v T Z) *> r) /\
  okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\ (Ew Z = Ew W - Z.of_nat (ckW W Z))%Z /\ ckW W Z <= 4 * k /\ k <= 3 * length W /\
  (forall i, i < k -> ~ okG (itw i W)).
Proof.
  intros HH HI Hne HE k Z.
  destruct (mpost_R v T Hd W (3 * length W) 0 0 HH HI Hne HE (le_n _)) as (A & _ & C). fold k in A, C. fold Z in A, C.
  split; [|exact C].
  destruct (mpost_ok _ _ _ _ _ _ _ _ _ _ A) as (R & _). specialize (R l n r).
  replace (k + 0 - 0) with k in R by lia. replace (ckW W Z + 0 - 0) with (ckW W Z) in R by lia.
  destruct R as [[E1 E2]|[_ R]]; [|exact (progress_evstep _ _ _ R)].
  rewrite E2. replace (3 * k + n) with n by lia. apply evstep_refl.
Qed.
End lin3e88_law.

Module lin3e90_pair.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Inductive tch (D0 : list nat) : list nat -> list nat -> nat -> Prop :=
| tch0 D : tch D0 D D 0
| tchS D D1 D2 j : dsc (rev D0) D = DTurn (D0 ++ D1) -> length D1 = length D -> tch D0 D1 D2 j -> tch D0 D D2 (S j).
Theorem preT D0 : forall m D, potD 1 D <= m -> Inv D -> D <> [] ->
  exists j D' K1, j <= m /\ tch D0 D D' j /\ Inv D' /\ fin D' = fin D /\ length D' = length D /\ potD 1 D' <= potD 1 D /\
    dsc (rev D0) D' = DEnd (K1 ++ rev D0) /\ AK K1 /\ st K1 = fin D' /\ length K1 = length D' /\ potD 1 (rev K1) <= potD 1 D'.
Proof.
  induction m as [|m IH]; intros D Hm HI Hne;
    pose proof (scan (rev D0) D [] Hne (conj I HI)) as HS; cbn [app rev st length] in HS; fold (fin D) in HS;
    destruct (dsc (rev D0) D) as [Dt|Ke|] eqn:ES; try contradiction.
  - destruct HS as (D1 & E1 & E2 & E3 & E4 & E5). lia.
  - destruct HS as (K1 & E1 & E2 & E3 & E4 & E5 & _). exists 0, D, K1. subst Ke.
    repeat split; try assumption; try lia. constructor.
  - destruct HS as (D1 & E1 & E2 & E3 & E4 & E5). rewrite rev_involutive in E1. subst Dt.
    assert (Hne1 : D1 <> []) by (intro E; subst D1; destruct D; [congruence|discriminate]).
    destruct (IH D1 ltac:(lia) E2 Hne1) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    exists (S j), D', K1. repeat split; try assumption; try lia; try congruence.
    econstructor; [exact ES|lia|exact P0].
  - destruct HS as (K1 & E1 & E2 & E3 & E4 & E5 & _). exists 0, D, K1. subst Ke.
    repeat split; try assumption; try lia. constructor.
Qed.
Lemma dturn_sound D D' T : dsc [] D = DTurn D' -> roundT (enc (2 :: D)) T = Some (enc (2 :: D'), T, 0).
Proof.
  intro H. pose proof (dsc_sw D []) as HS. rewrite H in HS. destruct HS as (K1 & W & E1 & E2).
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [roundT]. change (stkL []) with [3] in E1. rewrite E1, E2. reflexivity.
Qed.
Lemma tch_P D0 T : Forall (fun x => x <= 1) D0 -> forall D D' j, tch D0 D D' j -> forall l n r,
  cfgR l n (enc (2 :: D0 ++ D)) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ D')) (tc T *> r).
Proof.
  intros H0 D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros l n r; [apply evstep_refl|].
  assert (E' : dsc [] (D0 ++ D) = DTurn (D0 ++ D1)) by (rewrite (dsc_push D0 H0 [] D), app_nil_r; exact E).
  eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r (dturn_sound _ _ T E'))|].
  replace (3 * S j + n) with (3 * j + (3 + n)) by lia. apply IH.
Qed.
Lemma app_split_tail {A} (P : list A) : forall C D E, P ++ D = C ++ E -> length E <= length D -> exists B, D = B ++ E /\ C = P ++ B.
Proof.
  induction P as [|a P IH]; intros C D E H L; [exists C; split; [exact H|reflexivity]|].
  destruct C as [|c C].
  - exfalso. apply (f_equal (@length A)) in H. cbn [app length] in H. rewrite length_app in H. lia.
  - cbn [app] in H. injection H as <- H. destruct (IH C D E H L) as (B & E1 & E2). exists B. split; [exact E1|]. cbn [app]. f_equal. exact E2.
Qed.
Lemma tch_last D0 : forall D D' j, tch D0 D D' j -> forall B, D = B ++ [0] -> exists B', D' = B' ++ [0].
Proof.
  intros D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B EB; [eauto|]. subst D.
  rewrite dsc_app in E. destruct (dsc (rev D0) B) as [Dt|K2|]; try discriminate. injection E as E.
  destruct (app_split_tail D0 Dt D1 [0] (eq_sym E) ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
  exact (IH B1 E1).
Qed.
Lemma vturn B lo D' : lo <= 2 -> dsc [] (B ++ [lo]) = DTurn D' ->
  exists B' lo', D' = B' ++ [lo'] /\ lo' <= 2 /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', 0).
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|K2|] eqn:EB; [| |discriminate].
  - injection H as <-. exists Dt, lo. split; [reflexivity|]. split; [exact Hl|]. apply dturn_sound; exact EB.
  - pose proof (dsc_sw B []) as HS. rewrite EB in HS. change (stkL []) with [3] in HS.
    destruct lo as [|[|[|lo]]]; [discriminate|discriminate| |lia].
    cbn [dsc Nat.leb] in H. destruct K2 as [|p K']; [discriminate|]. destruct p as [|p].
    + cbn [Nat.leb] in H. destruct K'; discriminate.
    + cbn [Nat.leb Nat.sub] in H. rewrite Nat.sub_0_r in H. injection H as <-. exists (rev K' ++ [p]), 0.
      split; [rewrite <- app_assoc; reflexivity|]. split; [lia|].
      change (enc (2 :: B)) with (Tp :: T1 :: enc B). cbn [roundT]. rewrite HS.
      change (stkL (S p :: K')) with (S (S (S p)) :: stkL K'). cbn [endT tailOf Nat.leb Nat.sub]. rewrite Nat.sub_0_r.
      pose proof (walk_turn K' p [] [] eq_refl) as HW. cbn [enc] in HW. rewrite HW. reflexivity.
Qed.
Lemma tch_V D0 : Forall (fun x => x <= 1) D0 -> forall D D' j, tch D0 D D' j -> forall B lo, D = B ++ [lo; 0] -> lo <= 2 ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ forall l n r,
    cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B lo EB Hl.
  - exists B, lo. split; [exact EB|]. split; [exact Hl|]. intros l n r. apply evstep_refl.
  - subst D. assert (E' : dsc [] (((D0 ++ B) ++ [lo]) ++ [0]) = DTurn (D0 ++ D1)).
    { rewrite <- !app_assoc. cbn [app]. rewrite (dsc_push D0 H0 [] (B ++ [lo; 0])), app_nil_r. exact E. }
    rewrite dsc_app in E'. destruct (dsc [] ((D0 ++ B) ++ [lo])) as [Dv|Kv|] eqn:EV; try discriminate. injection E' as E'.
    destruct (vturn (D0 ++ B) lo Dv Hl EV) as (Bv & lo' & -> & Hl' & HR).
    rewrite <- app_assoc in E'. cbn [app] in E'.
    destruct (app_split_tail D0 Bv D1 [lo'; 0] (eq_sym E') ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & E2).
    subst Bv. destruct (IH B1 lo' E1 Hl') as (B' & lo2 & F1 & F2 & R).
    exists B', lo2. split; [exact F1|]. split; [exact F2|]. intros l n r.
    eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r HR)|].
    replace (3 * S j + n) with (3 * j + (3 + n)) by lia. apply R.
Qed.
Lemma dsc_end0 K B Kf : dsc K (B ++ [0]) = DEnd Kf -> exists K', Kf = 0 :: K'.
Proof. rewrite dsc_app. destruct (dsc K B); try discriminate. cbn. intro H; injection H as <-. eauto. Qed.
Lemma sweep_end D K : dsc [] D = DEnd K -> sweepE [3] (enc D) = End (stkL K).
Proof. intro H. pose proof (dsc_sw D []) as HS. rewrite H in HS. exact HS. Qed.
Lemma vend B lo Kf g : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ l <= 1 /\ sweepE [3] (enc B) = End Ks /\
    mend Ks (tailOf lo) g = match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end.
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
  pose proof (sweep_end B Kb EB) as HS.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn in H. injection H as <-. exists 1, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (stkL (0 :: pp :: K'')). repeat split; try lia; try assumption.
Qed.
Lemma wt Kc p R Dr (T : tailT) (c : nat) : R = enc Dr ->
  omap3 (walk (stkL Kc) (repeat Tp p ++ T1 :: R)) T c = Some (enc (2 :: rev Kc ++ p :: Dr), T, c).
Proof. intro E. rewrite (walk_turn Kc p R Dr E). reflexivity. Qed.
Definition vdg (l g : nat) : list nat := match g with 1 => [l + 2] | 2 => [l + 5; 0] | _ => [l + 6; 0] end.
Definition vT (g : nat) : tailT := match g with 1 => t1 | _ => tE end.
Definition vc (g : nat) : nat := match g with 1 => 0 | _ => 4 end.
Lemma v2W_walk l g Kc : l <= 1 -> 1 <= g <= 3 ->
  match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end
  = Some (enc (2 :: rev Kc ++ vdg l g), vT g, vc g).
Proof.
  intros Hl Hg. destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [tailOf v2W vdg vT vc Nat.add].
  - exact (wt Kc 2 [] [] t1 0 eq_refl).
  - exact (wt Kc 5 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 6 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 3 [] [] t1 0 eq_refl).
  - exact (wt Kc 6 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 7 [T0] [0] tE 4 eq_refl).
Qed.
Lemma pdig_ab x : exists a b, pdig x = [a; b] /\ a <= 1 /\ b <= 2.
Proof. destruct x; cbn [pdig]; do 2 eexists; (split; [reflexivity|lia]). Qed.
Lemma potD_pair a b R pos : a <= 1 -> b <= 2 -> R <> [] -> Nat.even (length R) = false ->
  potD pos (a :: b :: R) <= 1 + potD (S (S pos)) R.
Proof.
  intros Ha Hb HR HE. rewrite potD_cons by discriminate. rewrite (potD_cons _ b R HR). cbn [length]. rewrite evS, HE. cbn [negb].
  replace (a - 1) with 0 by lia. lia.
Qed.
Lemma potD_dg X : forall pos E, E <> [] -> Nat.even (length E) = false -> potD pos (dg X ++ E) <= length X + potD (pos + 2 * length X) E.
Proof.
  induction X as [|x v IH]; intros pos E HE HV.
  - cbn [dg app length]. replace (pos + 2 * 0) with pos by lia. lia.
  - cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb). cbn [app].
    assert (HR : dg v ++ E <> []) by (intro E0; apply app_eq_nil in E0; tauto).
    assert (HL : Nat.even (length (dg v ++ E)) = false) by (rewrite length_app, dg_len, Nat.add_comm, Nat.even_add_mul_2; exact HV).
    pose proof (potD_pair a b _ pos Ha Hb HR HL) as H1. specialize (IH (S (S pos)) E HE HV). cbn [length].
    replace (pos + 2 * S (length v)) with (S (S pos) + 2 * length v) by lia. lia.
Qed.
Fixpoint exs (K : list nat) : nat := match K with [] => 0 | d :: K' => (d - 1) + exs K' end.
Lemma exs_potK K : forall hi, exs K <= potK hi K.
Proof. induction K as [|d K IH]; intro hi; [cbn; lia|]. cbn [exs potK length]. specialize (IH (negb hi)). destruct hi; nia. Qed.
Lemma potK_exs K : forall hi, potK hi K <= 2 * length K * exs K.
Proof. induction K as [|d K IH]; intro hi; [cbn; lia|]. cbn [exs potK length]. specialize (IH (negb hi)). destruct hi; nia. Qed.
Lemma AD_dg X : forall s t, (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z -> AD (s, t) (dg X).
Proof.
  induction X as [|x v IH]; intros s t Hs Ht H; [exact I|].
  cbn [Ew length] in H. pose proof (Ew_ub v) as HU. pose proof (p4pos (S (length v))) as HP.
  set (P := (4 ^ Z.of_nat (S (length v)))%Z) in *.
  assert (HT : (0 <= 4 * t + edg x)%Z) by nia.
  cbn [dg]. apply AD_app. split.
  - destruct x; cbn [pdig AD edg] in *; unfold step, hf; cbn [fst snd Nat.div2 Z.of_nat]; repeat split; lia.
  - rewrite stD_pair. apply IH; [destruct x; cbn [edg]; lia|exact HT|].
    unfold P in H. rewrite p4S in H. lia.
Qed.
Lemma fin_dg0 X : (2 * fst (fin (dg X ++ [0%nat])) = Ew X /\ 2 * snd (fin (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  unfold fin. rewrite stD_app. destruct (stD_dg X 0 0) as [A B]. destruct (stD (0, 0)%Z (dg X)) as [s t].
  cbn [stD fst snd] in *. unfold step. cbn [fst snd]. lia.
Qed.
Lemma Inv_dg0 X : (0 <= Ew X)%Z -> Inv (dg X ++ [0]).
Proof.
  intro H. unfold Inv. apply AD_app. split; [apply AD_dg; lia|].
  destruct (stD_dg X 0 0) as [A B]. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (stD (0, 0)%Z (dg X)) as [s t]. cbn [AD fst snd] in *. split; [change (hf 0) with 0%Z; lia|exact I].
Qed.
Lemma potD_dg0 X : potD 1 (dg X ++ [0]) <= length X.
Proof. pose proof (potD_dg X 1 [0] ltac:(discriminate) eq_refl) as H. cbn [potD] in H. lia. Qed.
Theorem finish T Hd Dn m q : T = tE \/ T = t1 -> hok Hd = true -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs Dn)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs Dn - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc T *> r).
Proof.
  intros HT HH HI Hm HL Hq HF.
  destruct (gnorm T Hd HT (hok_le Hd HH) m Dn Hm HI ltac:(lia)) as (k1 & c1 & D' & Hk & Hc & P1 & P2 & P3 & P4 & R).
  destruct (PF_form D' P1) as (Hd2 & W & -> & L1 & L2).
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]). subst Hd2. cbn [app length] in *.
  assert (LW : length W = q) by lia.
  destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  destruct (norm_run false T Hd W) with (l := const s0) (n := 0) (r := const s0) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _);
    [exact HH|exact HT|exact HWne|lia|].
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *.
  exists Z, (k1 + k), (c1 + ckW W Z). split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (norm_run false T Hd W l (3 * k1 + n) r HH HT HWne ltac:(lia)) as (R2 & _). cbn [rin tin] in R2.
  fold k in R2. fold Z in R2. replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact R2.
Qed.
End lin3e90_pair.

Module lin3e90_mark.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma Eh_S Hd X Z : length Z = S (length X) -> (Eh Hd Z - 4 * Eh Hd X = Ew Z - 4 * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, (p4S (S (length X))). lia. Qed.
Lemma Eh_same Hd X Z : length Z = length X -> (Eh Hd Z - Eh Hd X = Ew Z - Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L. lia. Qed.
Lemma preP_law Hd X T : hok Hd = true -> (0 <= Ew X)%Z ->
  exists j K2 D',
    AK (0 :: K2) /\ (2 * fst (st (0%nat :: K2)) = Ew X)%Z /\ (2 * snd (st (0%nat :: K2)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K2 = 2 * length X /\ potD 1 (rev (0 :: K2)) <= length X /\
    sweepE [3] (enc (Hd ++ D')) = End (stkL (0 :: K2 ++ rev Hd)) /\
    forall l n r, cfgR l n (regP Hd X) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: Hd ++ D')) (tc T *> r).
Proof.
  intros HH HE. pose proof (hok_le Hd HH) as H0.
  assert (Hne : dg X ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd (length X) (dg X ++ [0]) (potD_dg0 X) (Inv_dg0 X HE) Hne)
    as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last Hd _ _ _ P0 (dg X) eq_refl) as (B' & EB).
  assert (E' : dsc [] (Hd ++ D') = DEnd (K1 ++ rev Hd)) by (rewrite (dsc_push Hd H0 [] D'), app_nil_r; exact P5).
  assert (LD : length D' = 2 * length X + 1) by (rewrite P3, length_app, dg_len; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0).
  { rewrite EB, app_assoc in E'. destruct (dsc_end0 _ _ _ E') as (K' & EK). cbn [app] in EK. congruence. }
  subst k. destruct (fin_dg0 X) as [F1 F2]. rewrite <- P2, <- P7 in F1, F2.
  exists j, K2, D'. split; [exact P6|]. split; [exact F1|]. split; [exact F2|]. split; [cbn [length] in P8; lia|].
  split; [pose proof (potD_dg0 X); lia|]. split; [exact (sweep_end _ _ E')|].
  intros l n r. exact (tch_P Hd T H0 _ _ _ P0 l n r).
Qed.
Lemma plo_le y : plo y <= 2. Proof. destruct y; cbn; lia. Qed.
Lemma preV_law Hd X g : hok Hd = true -> X <> [] -> (0 <= Ew X)%Z -> 1 <= g <= 3 ->
  exists j l K1c B' lo', l <= 1 /\
    AK (0 :: l :: K1c) /\ (2 * fst (st (0%nat :: l :: K1c)) = Ew X)%Z /\
    (2 * snd (st (0%nat :: l :: K1c)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K1c + 1 = 2 * length X /\ potD 1 (rev (0 :: l :: K1c)) <= length X /\
    mcontact (enc (2 :: Hd ++ B')) (tailOf lo') g = Some (enc (2 :: Hd ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (regV Hd X) (tc (vtail X) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: Hd ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros HH HX HE Hg. pose proof (hok_le Hd HH) as H0. destruct (snoc_ex X HX) as (u & y & EX).
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  assert (Hne : dg X ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd (length X) (dg X ++ [0]) (potD_dg0 X) (Inv_dg0 X HE) Hne)
    as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V Hd H0 _ _ _ P0 _ _ ED (plo_le y)) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((Hd ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev Hd)).
  { rewrite <- app_assoc, <- EB, (dsc_push Hd H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = 2 * length X + 1) by (rewrite P3, length_app, dg_len; cbn [length]; lia).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (vend _ _ _ g Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  destruct (fin_dg0 X) as [F1 F2]. rewrite <- P2, <- P7 in F1, F2.
  exists j, l, K1c, B', lo'. split; [exact Hl|]. split; [exact P6|]. split; [exact F1|]. split; [exact F2|].
  split; [cbn [length] in P8; lia|]. split; [pose proof (potD_dg0 X); lia|]. split.
  - change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [mcontact]. rewrite HS, HM, (v2W_walk l g Kc Hl Hg).
    rewrite <- EK, rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
  - intros l0 n r. specialize (R l0 n r). rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. exact R.
Qed.
Lemma dn_tEg3 X : (2 <= Ew X)%Z ->
  Inv (dg X ++ [0; 3; 0]) /\ (2 * fs (dg X ++ [0; 3; 0]%nat) = 4 * Ew X - 8)%Z /\ potD 1 (dg X ++ [0; 3; 0]) <= length X + 2.
Proof.
  intro HE. destruct (fin_dg0 X) as [F1 F2]. pose proof (Inv_dg0 X ltac:(lia)) as HI. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  change (dg X ++ [0; 3; 0]) with (dg X ++ [0] ++ [3; 0]). rewrite app_assoc. unfold Inv, fs, fin in *.
  rewrite stD_app. destruct (stD (0, 0)%Z (dg X ++ [0])) as [s t] eqn:ES. cbn [fst snd] in *. split; [|split].
  - apply AD_app. split; [exact HI|]. rewrite ES. cbn [AD]. unfold step, hf. cbn [fst snd Nat.div2]. repeat split; lia.
  - cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite <- app_assoc. pose proof (potD_dg X 1 [0; 3; 0] ltac:(discriminate) eq_refl) as H.
    cbn [app potD length Nat.even Nat.sub] in *. lia.
Qed.
Lemma dn_t1g1 K2 : AK (0 :: K2) -> (3 <= snd (st (0%nat :: K2)))%Z -> (-2 <= fst (st (0%nat :: K2)))%Z ->
  Inv (rev K2 ++ [2; 0; 0]) /\ fs (rev K2 ++ [2; 0; 0]) = (4 * fst (st (0%nat :: K2)) + 10)%Z /\
  potD 1 (rev K2 ++ [2; 0; 0]) = potD 1 (rev (0 :: K2)) + 2 * S (length K2).
Proof.
  cbn [AK st]. intros [_ HA]. destruct (st K2) as [s t] eqn:ES. unfold step. cbn [fst snd]. intros H1 H2.
  assert (HJ : J K2 [2; 0; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step, hf. cbn [fst snd Nat.div2]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD Nat.sub]. lia.
Qed.
Lemma dn_t1g3 b K3 : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  Inv (rev (S b :: K3) ++ [3; 0; 0]) /\ fs (rev (S b :: K3) ++ [3; 0; 0]) = (4 * fst (st (0%nat :: b :: K3)) + 6)%Z /\
  potD 1 (rev (S b :: K3) ++ [3; 0; 0]) <= potD 1 (rev (0 :: b :: K3)) + 1 + 4 * (length K3 + 2).
Proof.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [3; 0; 0]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step, hf.
    cbn [fst snd Nat.div2]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb Nat.sub]. lia.
Qed.
Lemma dn_v23 l K1c e : l <= 1 -> 5 <= e <= 6 -> AK (0 :: l :: K1c) -> (14 <= fst (st (0%nat :: l :: K1c)))%Z -> (1 <= snd (st (0%nat :: l :: K1c)))%Z ->
  Inv (rev K1c ++ [l + e; 0]) /\ fs (rev K1c ++ [l + e; 0]) = (fst (st (0%nat :: l :: K1c)) - 2 * Z.of_nat e)%Z /\
  potD 1 (rev K1c ++ [l + e; 0]) <= potD 1 (rev (0 :: l :: K1c)) + e.
Proof.
  intros Hl He. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec (l + e)).
  assert (HJ : J K1c [l + e; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb]. lia.
Qed.
Theorem marker_tE_g3_law Hd X : hok Hd = true -> (4 * Z.of_nat (length X) + 8 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) + 4)%Z /\ c <= 16 * length X + 24 /\
    forall l n r, cfgR l n (regP Hd X) (tc tE *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HE. destruct (dn_tEg3 X ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish tE Hd (dg X ++ [0; 3; 0]) (length X + 2) (S (length X)) (or_introl eq_refl) HH I1 I3
              ltac:(rewrite length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. assert (EM : mabs (regP Hd X) tE 3 = Some (regP Hd X ++ dgt 3 ++ [T0], tE, 0, 0)) by reflexivity.
  pose proof (mabs_run _ _ _ _ _ _ _ l n ([S0]^^c *> r) EM) as RM. cbn [lpow Str_app] in RM. replace (3 * 0 + n) with n in RM by lia.
  destruct RM as [[_ E1]|[E1 _]]; [|lia]. cbn [lpow Str_app]. rewrite E1.
  replace (regP Hd X ++ dgt 3 ++ [T0]) with (enc (2 :: Hd ++ dg X ++ [0; 3; 0])); [apply R|].
  unfold regP. change (dgt 3 ++ [T0]) with (enc [3; 0]). rewrite <- enc_app. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem marker_t1_g1_law Hd X : hok Hd = true -> (Ew X + 8 <= 4 * 4 ^ Z.of_nat (length X))%Z -> (8 * Z.of_nat (length X) + 1 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 1) + 28)%Z /\ c <= 32 * length X + 28 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HU HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  destruct (dn_t1g1 K2 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev K2 ++ [2; 0; 0]) (5 * length X + 2) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : mcontact (enc (2 :: Hd ++ D')) t1 1 = Some (enc (2 :: Hd ++ rev K2 ++ [2; 0; 0]), t1, 4)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [mcontact]. rewrite B6.
    change (stkL (0 :: K2 ++ rev Hd)) with (2 :: stkL (K2 ++ rev Hd)). cbn [mend].
    rewrite (wt (K2 ++ rev Hd) 2 [T0; T0] [0; 0] t1 4 eq_refl), rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem marker_t1_g3_law Hd X : hok Hd = true -> (12 * Z.of_nat (length X) + 6 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) + 28)%Z /\ c <= 48 * length X + 40 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in B4; lia|]. cbn [length] in B4.
  destruct (dn_t1g3 b K3 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev (S b :: K3) ++ [3; 0; 0]) (9 * length X + 5) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : mcontact (enc (2 :: Hd ++ D')) t1 3 = Some (enc (2 :: Hd ++ rev (S b :: K3) ++ [3; 0; 0]), t1, 4)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [mcontact]. rewrite B6.
    change (stkL (0 :: (b :: K3) ++ rev Hd)) with (2 :: S (S b) :: stkL (K3 ++ rev Hd)). cbn [mend].
    change (S (S (S b)) :: stkL (K3 ++ rev Hd)) with (stkL (S b :: K3 ++ rev Hd)).
    rewrite (wt (S b :: K3 ++ rev Hd) 3 [T0; T0] [0; 0] t1 4 eq_refl).
    change (S b :: K3 ++ rev Hd) with ((S b :: K3) ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Lemma marker_V_g23 Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 -> (16 * Z.of_nat (length X) + 8 * Z.of_nat g + 28 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh Hd Z + Z.of_nat c = Eh Hd X - 4 * Z.of_nat g - 8)%Z /\ c <= 16 * length X + 4 * g + 20 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX Hg HE.
  destruct (preV_law Hd X g HH HX ltac:(lia) ltac:(lia)) as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & B5 & EM & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_v23 l K1c (g + 3) Hl ltac:(lia) B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  assert (EV : vdg l g = [l + (g + 3); 0] /\ vT g = tE /\ vc g = 4).
  { destruct g as [|[|[|[|g]]]]; try lia; cbn [vdg vT vc]; repeat split; repeat f_equal; lia. }
  destruct EV as (EV1 & EV2 & EV3). rewrite EV1, EV2, EV3 in EM.
  destruct (finish tE Hd (rev K1c ++ [l + (g + 3); 0]) (length X + (g + 3)) (length X) (or_introl eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_same Hd X Z A3); lia|]. split; [lia|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem marker_V_g2_law Hd X : hok Hd = true -> X <> [] -> (16 * Z.of_nat (length X) + 44 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh Hd Z + Z.of_nat c = Eh Hd X - 2 - 14)%Z /\ c <= 16 * length X + 28 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^2 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE. destruct (marker_V_g23 Hd X 2 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
Theorem marker_V_g3_law Hd X : hok Hd = true -> X <> [] -> (16 * Z.of_nat (length X) + 52 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh Hd Z + Z.of_nat c = Eh Hd X - 3 - 17)%Z /\ c <= 16 * length X + 32 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE. destruct (marker_V_g23 Hd X 3 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
End lin3e90_mark.

Module lin3e90_endw.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e86_obj lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma vendO B lo Kf : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ l <= 1 /\ sweepE [3] (enc B) = End Ks /\
    forall g o, oend Ks (tailOf lo) g o = option_map (pushK (stkL Kc)) (match l with 0 => d11 g o | _ => d011 g o end).
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
  pose proof (sweep_end B Kb EB) as HS.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn in H. injection H as <-. exists 1, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (stkL (0 :: pp :: K'')). repeat split; try lia; try assumption.
Qed.
Lemma walk_push Dg Kc p R Dr : R = enc Dr ->
  walk (map (fun x => 2 + x) Dg ++ stkL Kc) (repeat Tp p ++ T1 :: R) = Some (enc (2 :: rev Kc ++ rev Dg ++ p :: Dr)).
Proof.
  intro E. replace (map (fun x => 2 + x) Dg ++ stkL Kc) with (stkL (Dg ++ Kc)) by (unfold stkL; rewrite map_app, app_assoc; reflexivity).
  rewrite (walk_turn (Dg ++ Kc) p R Dr E), rev_app_distr, <- app_assoc. reflexivity.
Qed.
Ltac wp Dg Kc p R Dr := let H := fresh in pose proof (walk_push Dg Kc p R Dr eq_refl) as H; cbn [map Nat.add repeat app] in H;
  cbn [app]; rewrite H; clear H.
Lemma preVO_law Hd X : hok Hd = true -> X <> [] -> (0 <= Ew X)%Z ->
  exists j l K1c B' lo' Ks, l <= 1 /\
    AK (0 :: l :: K1c) /\ (2 * fst (st (0%nat :: l :: K1c)) = Ew X)%Z /\
    (2 * snd (st (0%nat :: l :: K1c)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K1c + 1 = 2 * length X /\ potD 1 (rev (0 :: l :: K1c)) <= length X /\
    sweepE [3] (enc (Hd ++ B')) = End Ks /\
    (forall g o, oend Ks (tailOf lo') g o = option_map (pushK (stkL (K1c ++ rev Hd))) (match l with 0 => d11 g o | _ => d011 g o end)) /\
    forall l0 n r, cfgR l0 n (regV Hd X) (tc (vtail X) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: Hd ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros HH HX HE. pose proof (hok_le Hd HH) as H0. destruct (snoc_ex X HX) as (u & y & EX).
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  assert (Hne : dg X ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd (length X) (dg X ++ [0]) (potD_dg0 X) (Inv_dg0 X HE) Hne)
    as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V Hd H0 _ _ _ P0 _ _ ED (plo_le y)) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((Hd ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev Hd)).
  { rewrite <- app_assoc, <- EB, (dsc_push Hd H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = 2 * length X + 1) by (rewrite P3, length_app, dg_len; cbn [length]; lia).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (vendO _ _ _ Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  destruct (fin_dg0 X) as [F1 F2]. rewrite <- P2, <- P7 in F1, F2.
  exists j, l, K1c, B', lo', Ks. split; [exact Hl|]. split; [exact P6|]. split; [exact F1|]. split; [exact F2|].
  split; [cbn [length] in P8; lia|]. split; [pose proof (potD_dg0 X); lia|]. split; [exact HS|]. split; [rewrite EK; exact HM|].
  intros l0 n r. specialize (R l0 n r). rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. exact R.
Qed.
Lemma dn_VDb23 l K1c e : l <= 1 -> 4 <= e <= 5 -> AK (0 :: l :: K1c) -> (14 <= fst (st (0%nat :: l :: K1c)))%Z -> (1 <= snd (st (0%nat :: l :: K1c)))%Z ->
  Inv (rev K1c ++ [l + e; 0; 2; 0]) /\ fs (rev K1c ++ [l + e; 0; 2; 0]) = (4 * fst (st (0%nat :: l :: K1c)) - 8 * Z.of_nat e - 2)%Z /\
  potD 1 (rev K1c ++ [l + e; 0; 2; 0]) <= potD 1 (rev (0 :: l :: K1c)) + e + 1.
Proof.
  intros Hl He. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec (l + e)).
  assert (HJ : J K1c [l + e; 0; 2; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb Nat.sub]. lia.
Qed.
Lemma endword_V_Db_g23 Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 -> (4 * Z.of_nat (length X) + 5 * Z.of_nat g + 18 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * Eh Hd X - 16 * Z.of_nat g - 32)%Z /\ c <= 16 * length X + 4 * g + 32 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HX Hg HE.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HS & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_VDb23 l K1c (g + 2) Hl ltac:(lia) B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev K1c ++ [l + (g + 2); 0; 2; 0]) (length X + (g + 2) + 1) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l0 n r.
  assert (EM : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') g ODb = Some (enc (2 :: Hd ++ rev K1c ++ [l + (g + 2); 0; 2; 0]), t1, 4, 0, None)).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HS, HO.
    destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [d11 d011 option_map pushK Nat.add].
    - wp [2; 0; 4] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp [2; 0; 5] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp [2; 0; 5] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp [2; 0; 6] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [lpow Str_app after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem endword_V_Db_g2_law Hd X : hok Hd = true -> X <> [] -> (4 * Z.of_nat (length X) + 28 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 2) - 56)%Z /\ c <= 16 * length X + 40 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^2 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Db_g23 Hd X 2 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
Theorem endword_V_Db_g3_law Hd X : hok Hd = true -> X <> [] -> (4 * Z.of_nat (length X) + 33 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) - 68)%Z /\ c <= 16 * length X + 44 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^3 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Db_g23 Hd X 3 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
End lin3e90_endw.

Module lin3e90_vfin.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure
 lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair.
Local Open Scope nat_scope.
Lemma walk_Tp K : walk (stkL K) [Tp] = Some (enc (2 :: rev K)).
Proof. rewrite (walk_stkL K [Tp] eq_refl). cbn [tl0]. rewrite app_nil_r. reflexivity. Qed.
Lemma vround_sound B lo D' c : lo <= 2 -> dround (B ++ [lo; 0]) = Some (D', c) ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', c).
Proof.
  intros Hl H. unfold dround in H. change (B ++ [lo; 0]) with (B ++ [lo] ++ [0]) in H. rewrite app_assoc, dsc_app in H.
  destruct (dsc [] (B ++ [lo])) as [Dv|Kv|] eqn:EV; [| |discriminate].
  - injection H as <- <-. destruct (vturn B lo Dv Hl EV) as (B' & lo' & -> & Hl' & HR).
    exists B', lo'. split; [rewrite <- app_assoc; reflexivity|]. split; [exact Hl'|exact HR].
  - cbn [dsc Nat.leb] in H. rewrite dsc_app in EV. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
    pose proof (sweep_end B Kb EB) as HS. change (enc (2 :: B)) with (Tp :: T1 :: enc B). cbn [roundT]. rewrite HS.
    destruct lo as [|[|[|lo]]]; [| | |lia].
    + cbn in EV. injection EV as <-. injection H as <- <-. exists (rev Kb), 1. split; [cbn [rev]; rewrite <- !app_assoc; reflexivity|]. split; [lia|].
      cbn [tailOf endT]. rewrite walk_Tp. reflexivity.
    + cbn in EV. injection EV as <-. injection H as <- <-. exists (rev Kb), 2. split; [cbn [rev]; rewrite <- !app_assoc; reflexivity|]. split; [lia|].
      cbn [tailOf endT]. rewrite walk_Tp. reflexivity.
    + cbn [dsc Nat.leb] in EV. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
      cbn in EV. injection EV as <-. injection H as <- <-. exists (rev (1 :: S pp :: K'')), 1. split; [cbn [rev]; rewrite <- !app_assoc; reflexivity|]. split; [lia|].
      change (stkL (0 :: pp :: K'')) with (2 :: S (S pp) :: stkL K''). cbn [tailOf endT Nat.leb Nat.eqb].
      change (3 :: S (S (S pp)) :: stkL K'') with (stkL (1 :: S pp :: K'')). rewrite walk_Tp. reflexivity.
Qed.
Theorem gnormV D0 : Forall (fun x => x <= 1) D0 -> forall m B lo, lo <= 2 -> potD 1 (B ++ [lo; 0]) <= m -> Inv (B ++ [lo; 0]) ->
  (2 * (Z.of_nat m + 1) <= fs (B ++ [lo; 0]%nat))%Z ->
  exists k c B' lo', 1 <= k <= m + 1 /\ c <= 4 * k /\ lo' <= 2 /\ PF (B' ++ [lo'; 0]) /\ Inv (B' ++ [lo'; 0]) /\ length B' = length B /\
    (2 * fs (B' ++ [lo'; 0]%nat) = 2 * fs (B ++ [lo; 0]%nat) - Z.of_nat c)%Z /\
    forall l n r, cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> [S0]^^c *> r) -[tm]->+
                  cfgR l (3 * k + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0.
  assert (ST : forall B lo, lo <= 2 -> Inv (B ++ [lo; 0]) -> (2 <= fs (B ++ [lo; 0]%nat))%Z ->
    exists B1 lo1 c1, lo1 <= 2 /\ Inv (B1 ++ [lo1; 0]) /\ (2 * fs (B1 ++ [lo1; 0]%nat) = 2 * fs (B ++ [lo; 0]%nat) - Z.of_nat c1)%Z /\
      length B1 = length B /\ (potD 1 (B1 ++ [lo1; 0]) + 1 <= potD 1 (B ++ [lo; 0]) \/ PF (B1 ++ [lo1; 0])) /\ c1 <= 4 /\
      forall l n r, cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> [S0]^^c1 *> r) -[tm]->+
                    cfgR l (3 + n) (enc (2 :: D0 ++ B1)) (tc (tailOf lo1) *> r)).
  { intros B lo Hl HI HF. destruct (round_safe D0 (B ++ [lo; 0]) H0 HI HF) as (D1 & c1 & E1 & E2 & E3 & _ & E4 & E5 & E6).
    rewrite app_assoc in E1. destruct (vround_sound (D0 ++ B) lo _ c1 Hl E1) as (Bv & lo1 & EB & Hl1 & HR).
    destruct (app_split_tail D0 Bv D1 [lo1; 0] EB ltac:(rewrite E4, length_app; cbn [length]; lia)) as (B1 & F1 & F2). subst D1 Bv.
    exists B1, lo1, c1. split; [exact Hl1|]. split; [exact E2|]. split; [exact E3|].
    split; [rewrite !length_app in E4; cbn [length] in E4; lia|]. split; [exact E5|]. split; [exact E6|].
    intros l n r. exact (roundT_sound _ _ _ _ _ l n r HR). }
  induction m as [|m IH]; intros B lo Hl Hm HI HF;
    destruct (ST B lo Hl HI ltac:(lia)) as (B1 & lo1 & c1 & Hl1 & E2 & E3 & E4 & E5 & E6 & HR).
  - destruct E5 as [E5|E5]; [lia|]. exists 1, c1, B1, lo1. repeat split; try assumption; try lia.
  - destruct E5 as [E5|E5].
    + destruct (IH B1 lo1 Hl1 ltac:(lia) E2 ltac:(lia)) as (k & c & B' & lo' & Hk & Hc & Hl' & P1 & P2 & P3 & P4 & R).
      exists (S k), (c1 + c), B', lo'. repeat split; try assumption; try lia.
      intros l n r. rewrite zsplit. eapply progress_trans; [apply HR|].
      replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R.
    + exists 1, c1, B1, lo1. repeat split; try assumption; try lia.
Qed.
Theorem finishV Hd B lo m q : hok Hd = true -> lo <= 2 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m -> length B + 1 = 2 * q -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs (B ++ [lo; 0]%nat))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs (B ++ [lo; 0]%nat) - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tailOf lo) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH Hl HI Hm HL Hq HF.
  destruct (gnormV Hd (hok_le Hd HH) m B lo Hl Hm HI ltac:(lia)) as (k1 & c1 & B' & lo' & Hk & Hc & Hl' & P1 & P2 & P3 & P4 & R).
  destruct (PF_form _ P1) as (Hd2 & W & EW & L1 & L2). rewrite length_app in L2. cbn [length] in L2.
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]). subst Hd2. cbn [app length] in *.
  assert (LW : length W = q) by lia.
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  destruct (snoc_ex W HWne) as (u & y & EU).
  assert (EB : B' = dg u ++ [phi_ y] /\ lo' = plo y).
  { rewrite EU, dg_snoc in EW. change (B' ++ [lo'; 0]) with (B' ++ [lo'] ++ [0]) in EW. rewrite !app_assoc in EW.
    apply app_inj_tail in EW. destruct EW as [EW _]. change (dg u ++ [phi_ y; plo y]) with (dg u ++ [phi_ y] ++ [plo y]) in EW.
    rewrite app_assoc in EW. apply app_inj_tail in EW. exact EW. }
  destruct EB as [-> ->].
  assert (ED : (dg u ++ [phi_ y]) ++ [plo y; 0] = dg W ++ [0]) by (rewrite EU, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in P4. destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  destruct (norm_run true tE Hd W) with (l := const s0) (n := 0) (r := const s0) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _);
    [exact HH|exact HWne|exact HWne|lia|].
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *.
  exists Z, (k1 + k), (c1 + ckW W Z). split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (norm_run true tE Hd W l (3 * k1 + n) r HH HWne HWne ltac:(lia)) as (R2 & _). cbn [rin tin] in R2.
  fold k in R2. fold Z in R2. replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia.
  replace (enc (2 :: Hd ++ dg u ++ [phi_ y])) with (regV Hd W); [replace (tailOf (plo y)) with (vtail W); [exact R2|]|].
  - rewrite EU. unfold vtail. rewrite last_snoc. reflexivity.
  - rewrite EU. unfold regV, vbody. rewrite removelast_snoc, last_snoc. reflexivity.
Qed.
End lin3e90_vfin.
