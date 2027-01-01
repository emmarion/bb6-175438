(* A register with its head digit, 0, 1 or none, as a word, and its value with that digit. *)
From L3 Require register_size price_register sweep_round contact_word.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require sweep_tape register_round register_jump word_block word_value digit_pass.
Import sweep_tape sweep_round register_round digit_pass register_jump word_block word_value machine_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import register_size.
Import ListNotations.
Local Open Scope nat_scope.
Definition regV (Hd : list nat) (X : list ps) : list rt := enc (vbody Hd X).
Definition hok (Hd : list nat) : bool := match Hd with [] => true | [h] => h <=? 1 | _ => false end.
Definition hv (Hd : list nat) : Z := match Hd with [h] => Z.of_nat h | _ => 0%Z end.
Definition Eh (Hd : list nat) (X : list ps) : Z := (Ew X - hv Hd * p4 (S (length X)))%Z.
Lemma hok_le Hd : hok Hd = true -> Forall (fun d => d <= 1) Hd.
Proof.
  destruct Hd as [|h [|h2 Hd]]; cbn [hok]; intro H; try discriminate; [constructor|].
  apply Nat.leb_le in H. constructor; [exact H|constructor].
Qed.
Lemma rl_dg w : rl (enc (dg w)) = 6 * length w + N.to_nat (cellsW w).
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [dg]. rewrite enc_app, rl_app, IH. cbn [cellsW length].
  destruct x; cbn [pdig enc dt repeat app rl rtl ccl]; lia.
Qed.
Definition hc (Hd : list nat) : nat := match Hd with [h] => 3 + h | _ => 0 end.
Lemma hok_cases Hd : hok Hd = true -> Hd = [] \/ Hd = [0] \/ Hd = [1].
Proof.
  destruct Hd as [|h [|h2 Hd]]; cbn [hok]; intro H; try discriminate; [tauto|].
  apply Nat.leb_le in H. destruct h as [|[|h]]; [tauto|tauto|lia].
Qed.
Lemma rl_regP Hd X : hok Hd = true -> rl (regP Hd X) = 6 * length X + N.to_nat (cellsW X) + 8 + hc Hd.
Proof.
  intros HH. unfold regP. rewrite !enc_app, !rl_app, rl_dg.
  destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [enc dt repeat app rl rtl hc]; lia.
Qed.
Lemma rl_regV Hd X : hok Hd = true -> X <> [] ->
  rl (regV Hd X) + tlen (vtail X) = 6 * length X + N.to_nat (cellsW X) + 4 + hc Hd.
Proof.
  intros HH HX. pose proof (price_register.vbody_cells Hd X HX) as E.
  assert (K : rl (enc Hd) = hc Hd) by (destruct (hok_cases Hd HH) as [->|[->| ->]]; reflexivity). rewrite rl_enc in K. unfold regV. lia.
Qed.
Definition tin (v : bool) (T : tailT) (X : list ps) : tailT := if v then vtail X else T.
Definition rin (v : bool) (Hd : list nat) (X : list ps) : list rt := if v then regV Hd X else regP Hd X.
Definition inOK (v : bool) (T : tailT) (X : list ps) : Prop := if v then X <> [] else T = tE \/ T = t1.
Lemma ne_len (w w' : list ps) : w <> [] -> length w' = length w -> w' <> [].
Proof. intros H L E. subst w'. destruct w; [congruence|discriminate]. Qed.
Definition hdc (c : bool) (Hd : list nat) : list nat := if c then [1] else Hd.
Lemma inOK_len v T (w w' : list ps) : inOK v T w -> w <> [] -> length w' = length w -> inOK v T w'.
Proof. destruct v; cbn [inOK]; intros H Hne L; [exact (ne_len w w' Hne L)|exact H]. Qed.
Lemma round_hd v T Hd w l n r : Forall (fun d => d <= 1) Hd -> inOK v T w -> (cyo w = true -> Hd = [0]) ->
  cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(if snd (rnd w) then 4 else 0) *> r) -[tm]->+
  cfgR l (3 + n) (rin v (hdc (cyo w) Hd) (rw w)) (tc (tin v T (rw w)) *> r).
Proof.
  intros HH HI HC. unfold cyo, rw in *.
  pose proof (digit_pass.bridgeR (if v then None else Some T) Hd w HH ltac:(destruct v; [destruct w; [destruct (HI eq_refl)|cbn; lia]|exact HI])) as B.
  destruct (rnd w) as [[w1 c1] e]. cbn [fst snd] in *.
  replace (addLast c1 (2 :: Hd)) with (2 :: hdc c1 Hd) in B by (destruct c1; [rewrite (HC eq_refl)|]; reflexivity).
  destruct v; exact (roundT_sound _ _ _ _ _ l n r B).
Qed.
(* The available head bit pays for at most one carry. The value drops
   by the exact count of zeros read, and every round adds three cells
   to the left counter. This holds in either register encoding. *)
Lemma runs_word i w (a : bool) : w <> [] -> cc i w <= (if a then 1 else 0) ->
  let ck := readW i w in
  exists c, c = (1 <=? cc i w) /\ (c = true -> a = true) /\
    (Ew (itw i w) = Ew w + b2z c * p4 (S (length w)) - Z.of_nat ck)%Z /\
    forall v T Hd, Forall (fun d => d <= 1) Hd -> inOK v T w -> (c = true -> Hd = [0]) ->
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^ck *> r) -[tm]->*
        cfgR l (3 * i + n) (rin v (hdc c Hd) (itw i w)) (tc (tin v T (itw i w)) *> r).
Proof.
  intros NE Ca ck. destruct (itw_law i w) as [V _]. unfold ck.
  assert (Run : forall v T Hd, Forall (fun d => d <= 1) Hd -> inOK v T w -> (1 <= cc i w -> Hd = [0]) -> cc i w <= 1 ->
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(readW i w) *> r) -[tm]->*
      cfgR l (3 * i + n) (rin v (hdc (1 <=? cc i w) Hd) (itw i w)) (tc (tin v T (itw i w)) *> r)).
  { clear a ck Ca V. revert w NE. induction i as [|i IH]; intros w NE v T Hd HH HI HC C1 l n r; [apply evstep_refl|]. cbn [cc readW itw] in *. rewrite zeros_add.
    eapply evstep_trans; [apply progress_evstep, (round_hd v T Hd w l n _ HH HI); intro Y; rewrite Y in HC; apply HC; lia|].
    replace (3 * S i + n) with (3 * i + (3 + n)) by lia. pose proof (rw_length w) as L.
    specialize (IH (rw w) (ne_len w _ NE L) v T (hdc (cyo w) Hd) ltac:(destruct (cyo w); [repeat constructor|exact HH]) (inOK_len _ _ _ _ HI NE L)).
    destruct (cyo w); [assert (Z : cc i (rw w) = 0) by lia; rewrite Z in *; exact (IH ltac:(lia) ltac:(lia) _ _ _)|exact (IH HC C1 _ _ _)]. }
  exists (1 <=? cc i w). split; [reflexivity|]. destruct (cc i w) as [|[|m]]; [| |destruct a; lia]; cbn [Nat.leb b2z] in *.
  - split; [discriminate|]. split; [lia|]. intros v T Hd HH HI _. exact (Run v T Hd HH HI ltac:(lia) ltac:(lia)).
  - split; [intros _; destruct a; [reflexivity|lia]|]. split; [lia|]. intros v T Hd HH HI HC. exact (Run v T Hd HH HI (fun _ => HC eq_refl) (le_n 1)).
Qed.
(* The value of a word is linear in its index. *)
Lemma ew_blk P rho : rho < Lp P -> okG (blk P rho) /\ (Ew (blk P rho) + Z.of_N (cellsW (blk P rho)) + 2 * Z.of_nat P = 3 * Z.of_nat rho)%Z.
Proof.
  intro H. destruct (word_ix P rho H) as [K V]. split; [exact K|]. pose proof (word_value.ix3 (blk P rho)) as I. rewrite blk_len in I. lia.
Qed.
Lemma fresh_word P : 1 <= P -> let w := wFresh P in
  okG w /\ w <> [] /\ length w = P /\
  (Ew w + Z.of_N (cellsW w) = p4 (S P) - 2 * Z.of_nat P - 10)%Z.
Proof.
  intros HP w. pose proof (word_value.Lp_ge5 P HP) as L5. assert (W : w = blk P (Lp P - 3)) by exact (top_blk 3 P).
  destruct (ew_blk P (Lp P - 3) ltac:(lia)) as (K & V). pose proof (LpN_Z P) as F. rewrite LpN_eq in F. rewrite <- W in K, V.
  assert (L : length w = P) by (rewrite W; apply blk_len).
  split; [exact K|split; [intro E; rewrite E in L; cbn in L; lia|split; [exact L|lia]]].
Qed.
Import price_register.
Local Open Scope Z_scope.
(* The price of a register counts its head digit: the digit 0 stands one full bank above the digit 1. *)
Lemma digit_hdd h : (h <= 1)%nat -> exists b, h = hdd b.
Proof. destruct h as [|[|h]]; [exists true|exists false|lia]; reflexivity. Qed.
Definition bank (hb : bool) (M : nat) : Z := if hb then p4 (S M) else 0.
Local Close Scope Z_scope.
Local Open Scope Z_scope.
(* THE PRICE OF A FRESH REGISTER at the gap 0 is the value of its word, with the head digit 0. *)
Lemma AP_fresh P : (1 <= P)%nat -> AP P = Ew (wFresh P) + p4 (S P).
Proof. intro H. destruct (fresh_word P H) as (_ & _ & _ & V). pose proof (Lp_Z P). unfold AP. fold (wFresh P) (kapG 3 P). unfold kapG. fold (wFresh P). rewrite LpN_eq. lia. Qed.
Lemma AP_four P : (1 <= P)%nat -> AP P mod 4 = 0.
Proof. intro H. rewrite (AP_fresh P H), register_size.fourS. destruct (Ew_mod4 (wFresh P)) as [k ->]. lia. Qed.
Lemma toll_mod4 P : (1 <= P)%nat -> exists k, tollL P = 4 * k.
Proof. intro H. pose proof (AP_four P H). destruct P as [|P]; [lia|]. unfold tollL. rewrite LpN_S. exists ((AP (S P) + 8 * Z.of_N (LpN P) + 8) / 4). lia. Qed.
