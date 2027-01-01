(* After a contact some digits are too large; they become a word again while the register reads blanks, and the new word follows from the value. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_two_die digit_sum register_head train_left.
From L3 Require Import frozen_word register_size.
Import ListNotations.

Module digit_repair.
Import register_round contact_child_words sweep_tape sweep_round register_head word_block machine_rules register_jump digit_pass digit_sum
 frozen_word.
Local Open Scope nat_scope.
Lemma dg_snoc w x : dg (w ++ [x]) = dg w ++ [phi_ x; plo x].
Proof. rewrite dg_app. cbn [dg]. rewrite app_nil_r, pdig_hl. reflexivity. Qed.
(* A word of any letters becomes a word of the register in at most one round for each letter. A round reads at most four cells. The head digit 0 pays a carry if there is one; from a value of at least 0 there is none. *)
Theorem word_settles v T Hd a W : Forall (fun d => d <= 1) Hd -> (a = true -> Hd = [0]) -> inOK v T W -> W <> [] ->
  (a = false -> (0 <= Ew W)%Z) ->
  exists c Z k ck, (c = true -> a = true) /\ okG Z /\ length Z = length W /\
    (Ew Z = Ew W + b2z c * p4 (S (length W)) - Z.of_nat ck)%Z /\ ck <= 4 * k /\ k <= length W /\
    forall l n r, cfgR l n (rin v Hd W) (tc (tin v T W) *> [S0]^^ck *> r) -[tm]->*
                  cfgR l (3 * k + n) (rin v (hdc c Hd) Z) (tc (tin v T Z) *> r).
Proof.
  intros HH HA HI NE HE. pose proof (readW_le (length W) W) as H.
  destruct (runs_word (length W) W a NE (one_carry W a HE)) as (c & _ & HC & E & R).
  exists c, (itw (length W) W), (length W), (readW (length W) W). split; [exact HC|]. split; [exact (settle W)|]. repeat (split; [first [assumption|apply itw_length|exact (le_n _)]|]). exact (R v T Hd HH HI (fun c1 => HA (HC c1))).
Qed.
Lemma st_end0 K3 b : st (0 :: S b :: K3) = (Z.sub (fst (st (0 :: b :: K3))) 2, Z.add (snd (st (0 :: b :: K3))) 2).
Proof. cbn [st]. unfold digit_sum.step. destruct (st K3) as [s t]. cbn [fst snd]. f_equal; lia. Qed.
Lemma st_end1 K2 f : st (f :: K2) = (Z.sub (fst (st (S f :: K2))) 1, Z.add (snd (st (S f :: K2))) 1).
Proof. cbn [st]. unfold digit_sum.step. destruct (st K2) as [s t]. cbn [fst snd]. f_equal; lia. Qed.
(* A pass that reads all digits and has carried once ends with a first sum of at least 2: after a carry both sums are at least 2, and digits up to 3 keep them there. *)
Lemma read_carry D : forall K K1, dsc K D = DEnd K1 -> AD (st K) D -> (0 <= fst (st K) /\ 0 <= snd (st K))%Z ->
  ((2 <= fst (st K) /\ 2 <= snd (st K))%Z -> (2 <= fst (stD (st K) D))%Z) /\ (Forall (fun d => d <= 1) D \/ (2 <= fst (stD (st K) D))%Z).
Proof.
  induction D as [|d D IH]; intros K K1 E A [X0 Y0]; [split; [exact (@proj1 _ _)|left; constructor]|]. cbn [dsc] in E. destruct A as [H A]. cbn [stD]. pose proof (hf_spec d) as Hd. destruct (Nat.leb_spec d 1) as [S|S].
  - destruct (IH (d :: K) K1 E A ltac:(cbn [st]; unfold digit_sum.step; cbn [fst snd]; lia)) as [I1 I2]. split.
    + intros [X Y]. apply I1. cbn [st]. unfold digit_sum.step. cbn [fst snd]. lia.
    + destruct I2 as [I2|I2]; [left; constructor; assumption|right; exact I2].
  - destruct K as [|p K]; [discriminate|]. destruct (Nat.leb_spec 1 p) as [P|P]; [discriminate|]. replace p with 0 in * by lia. destruct K as [|pp K]; [discriminate|].
    destruct (Nat.leb_spec d 3) as [T|T]; [|discriminate]. pose proof (st_carry K pp d S) as Q.
    assert (G : (2 <= fst (digit_sum.step (st (0%nat :: pp :: K)) d) /\ 2 <= snd (digit_sum.step (st (0%nat :: pp :: K)) d))%Z).
    { cbn [st] in *. unfold digit_sum.step in *. destruct (st K) as [s t]. cbn [fst snd] in *. lia. }
    destruct (IH _ K1 E ltac:(rewrite Q; exact A) ltac:(rewrite Q; change (st (d :: 0 :: pp :: K)) with (digit_sum.step (st (0 :: pp :: K)) d); lia)) as [I1 _]. rewrite Q in I1. change (st (d :: 0 :: pp :: K)) with (digit_sum.step (st (0 :: pp :: K)) d) in I1.
    split; [intros _; exact (I1 G)|right; exact (I1 G)].
Qed.
Lemma bits_alt K : Forall (fun d => d <= 1) K -> forall b, alt b K.
Proof. induction 1 as [|d K H _ IH]; intro b; [exact I|]. split; [destruct b; lia|apply IH]. Qed.
Lemma alt_parse : forall n K1, length K1 <= n -> alt true K1 ->
  exists Hd W, rev K1 = Hd ++ dg W /\ length Hd <= 1 /\ length Hd + 2 * length W = length K1.
Proof.
  induction n as [|n IH]; intros K1 Hn HA.
  - destruct K1; [|cbn in Hn; lia]. exists (@nil nat), (@nil ps). cbn. repeat split; lia.
  - destruct K1 as [|b [|a K2]].
    + exists (@nil nat), (@nil ps). cbn. repeat split; lia.
    + exists [b], (@nil ps). cbn. repeat split; lia.
    + cbn [alt negb] in HA. destruct HA as (Hb & Ha & HA).
      destruct (IH K2 ltac:(cbn in Hn; lia) HA) as (Hd & W & E & L1 & L2).
      assert (HX : exists x, pdig x = [a; b])
        by (destruct a as [|[|a]]; destruct b as [|[|[|b]]]; try lia;
            [exists pC|exists pD|exists pDp|exists pA|exists pB|exists pBp]; reflexivity).
      destruct HX as [x Hx]. exists Hd, (W ++ [x]).
      split; [cbn [rev]; rewrite E, dg_app; cbn [dg]; rewrite Hx, app_nil_r, <- !app_assoc; reflexivity|].
      split; [exact L1|]. rewrite length_app. cbn [length]. lia.
Qed.
Lemma PF_form D : PF D -> exists Hd W, D = Hd ++ dg W ++ [0] /\ length Hd <= 1 /\ length Hd + 2 * length W + 1 = length D.
Proof.
  intros (K1 & E & HA). destruct (alt_parse (length K1) K1 (le_n _) HA) as (Hd & W & E2 & L1 & L2).
  assert (HL : length D = S (length K1)) by (rewrite <- (length_rev D), E; reflexivity).
  exists Hd, W. apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. cbn [rev] in E. rewrite E2 in E.
  split; [rewrite E, <- app_assoc; reflexivity|]. split; [exact L1|lia].
Qed.
Lemma stD_pair x s t : stD (s, t) (pdig x) = (4 * s + 3 - edg x, 4 * t + edg x)%Z.
Proof. destruct x; cbn [pdig stD edg]; unfold digit_sum.step; cbn [fst snd]; f_equal; lia. Qed.
Lemma stD_dg W : forall s t,
  (4 * snd (stD (s, t) (dg W)) = 4 * p4 (length W) * t + Ew W /\
   4 * fst (stD (s, t) (dg W)) = 4 * p4 (length W) * s + 4 * p4 (length W) - 4 - Ew W)%Z.
Proof.
  induction W as [|x v IH]; intros s t.
  - cbn [dg stD length Ew fst snd]. change (p4 0)%Z with 1%Z. lia.
  - cbn [dg]. rewrite stD_app, stD_pair. destruct (IH (4 * s + 3 - edg x) (4 * t + edg x))%Z as [A B].
    cbn [length Ew]. rewrite !fourS. split; lia.
Qed.
(* After a nonempty scan the top digit is a bit. The first coordinate
   of st then determines it by parity, independently of all the turns. *)
Lemma end_bit K D k R : D <> [] -> dsc K D = DEnd (k :: R) -> k <= 1.
Proof.
  induction D as [|d D _] using rev_ind; [contradiction|].
  intros _ E. rewrite dsc_app in E.
  destruct (dsc K D) as [|S|]; try discriminate.
  cbn [dsc] in E. destruct (Nat.leb_spec d 1); [injection E; lia|].
  destruct S as [|[|p] [|q T]]; try discriminate.
  cbn [Nat.leb] in E. destruct (Nat.leb_spec d 3); [injection E; lia|discriminate].
Qed.
(* the end of a V word: the last digit is taken from the stack or it is a 2 which merges. The head stands in front of the stack Ks and the tail of lo; one move at most leads to Kc and l. *)
Definition Vend (lo l : nat) (Ks Kc : list nat) : Prop := (lo = l /\ Ks = Kc) \/ (lo = 2 /\ l = 0 /\ exists pp K, Kc = 1 :: S pp :: K /\ Ks = 0 :: pp :: K).
Lemma vend B lo Kf : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ l <= 1 /\ dsc [] B = DEnd Ks /\ Vend lo l Ks Kc.
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|]; try discriminate.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, Kb. repeat split; try lia. left; split; reflexivity.
  - cbn in H. injection H as <-. exists 1, Kb, Kb. repeat split; try lia. left; split; reflexivity.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (0 :: pp :: K''). repeat split; try lia. right; eauto 6.
Qed.
Lemma AD_dg X : forall s t, (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * p4 (length X) * t + Ew X)%Z -> AD (s, t) (dg X).
Proof.
  induction X as [|x v IH]; intros s t Hs Ht H; [exact I|].
  cbn [Ew length] in H. pose proof (Ew_ub v) as HU. pose proof (four_pos (S (length v))) as HP.
  set (P := (p4 (S (length v)))%Z) in *.
  assert (HT : (0 <= 4 * t + edg x)%Z) by nia.
  cbn [dg]. apply AD_app. split.
  - destruct x; cbn [pdig AD edg] in *; unfold digit_sum.step, hf; cbn [fst snd Nat.div2 Z.of_nat]; repeat split; lia.
  - rewrite stD_pair. apply IH; [destruct x; cbn [edg]; lia|exact HT|].
    unfold P in H. rewrite fourS in H. lia.
Qed.
(* The sums of the letters X and the last digit 0 behind any digits with the sums s and t *)
Lemma word_sums X s t : (2 * fst (stD (s, t) (dg X ++ [0%nat])) = 4 * p4 (length X) * t + Ew X /\
  2 * snd (stD (s, t) (dg X ++ [0%nat])) = 4 * p4 (length X) * s + 4 * p4 (length X) - 2 - Ew X)%Z.
Proof.
  destruct (stD_dg X s t) as [A B]. rewrite stD_app. destruct (stD (s, t) (dg X)) as [s' t']. cbn [stD fst snd] in *. unfold digit_sum.step. cbn [fst snd]. lia.
Qed.
Lemma word_AD X s t : (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * p4 (length X) * t + Ew X)%Z -> AD (s, t) (dg X ++ [0]).
Proof.
  intros Hs Ht H. apply AD_app. split; [exact (AD_dg X s t Hs Ht H)|]. destruct (stD_dg X s t) as [_ B]. pose proof (Ew_ub X) as HU. rewrite fourS in HU.
  destruct (stD (s, t) (dg X)) as [s' t']. cbn [AD fst snd] in *. change (hf 0) with 0%Z. split; [nia|exact I].
Qed.
Lemma Inv_dg0 X : (0 <= Ew X)%Z -> Inv (dg X ++ [0]).
Proof. intro H. apply word_AD; lia. Qed.
(* The register with its head: a digit h moves h or 1 - h scales from one sum to the other. *)
Lemma head_sums Hd X : hok Hd = true ->
  (2 * fst (fin (Hd ++ dg X ++ [0%nat])) = 4 * p4 (length X) * (Z.of_nat (length Hd) - hv Hd) + Ew X)%Z.
Proof.
  intro HH. destruct (hok_cases Hd HH) as [->|[->| ->]]; [pose proof (word_sums X 0 0)|pose proof (word_sums X 0 1)|pose proof (word_sums X 1 0)];
    unfold fin; cbn [app length hv stD]; [|change (digit_sum.step (0, 0)%Z 0) with (0, 1)%Z|change (digit_sum.step (0, 0)%Z 1) with (1, 0)%Z]; lia.
Qed.
Lemma head_string Hd X : hok Hd = true -> (0 <= 4 * p4 (length X) * (Z.of_nat (length Hd) - hv Hd) + Ew X)%Z -> Inv (Hd ++ dg X ++ [0]).
Proof.
  intros HH HE. destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [app length hv] in *;
    [exact (Inv_dg0 X ltac:(lia))|exact (conj (Z.le_refl 0) (word_AD X 0 1 ltac:(lia) ltac:(lia) ltac:(lia)))|exact
      (conj (Z.le_refl 0) (word_AD X 1 0 ltac:(lia) ltac:(lia) ltac:(lia)))].
Qed.
(* In the V register the last two digits are carried by the tail.
   In the ordinary register the whole digit list stays on the left. *)
Definition bodyD (v : bool) (B : list nat) lo := if v then B ++ [lo; 0] else B.
Definition tipD (v : bool) T lo := if v then tailOf lo else T.
(* k passes over the digits D read c blanks and leave D2. Head and tape play no part in it. *)
Inductive pass_to : nat -> nat -> list nat -> list nat -> Prop :=
| pass0 D : pass_to 0 0 D D
| passS k c c1 D D1 D2 : dround D = Some (D1, c1) -> pass_to k c D1 D2 -> pass_to (S k) (c1 + c) D D2.
(* The same passes on the tape, behind any head and on either kind. *)
Theorem passes_run v T Hd : Forall (fun x => x <= 1) Hd -> forall k c D D', pass_to k c D D' -> c = 0 \/ T = tE \/ T = t1 -> forall B lo, lo <= 2 -> D = bodyD v B lo ->
  exists B' lo', D' = bodyD v B' lo' /\ lo' <= 2 /\ forall l n r,
    cfgR l n (enc (2 :: Hd ++ B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (enc (2 :: Hd ++ B')) (tc (tipD v T lo') *> r).
Proof.
  intros HH k c D D' R. induction R as [D|k c c1 D D1 D2 E R IH]; intros HT B lo Hl ->.
  { exists B, lo. split; [reflexivity|]. split; [exact Hl|]. intros. apply evstep_refl. }
  assert (P : exists B1 lo1, D1 = bodyD v B1 lo1 /\ lo1 <= 2 /\ roundT (2 :: Hd ++ B) (tipD v T lo) = Some (2 :: Hd ++ B1, tipD v T lo1, c1)).
  { assert (U : dfull [1] (Hd ++ bodyD v B lo) = Some ((1 :: Hd) ++ D1, c1)).
    { transitivity (dfull (rev Hd ++ [1]) (bodyD v B lo)); [unfold dfull; rewrite (dsc_push Hd HH); reflexivity|]. rewrite (dfull_under _ _ _ _ E), rev_app_distr, rev_involutive. reflexivity. }
    destruct v; cbn [bodyD tipD] in *.
    - destruct (pass_tail _ B lo _ _ Hl E) as (B1 & lo1 & -> & L1 & _). rewrite app_assoc in U.
      destruct (pass_tail _ (Hd ++ B) lo _ _ Hl U) as (Bv & lo2 & A & L2 & W). exists B1, lo1.
      change ((1 :: Hd) ++ B1 ++ [lo1] ++ [0] = Bv ++ [lo2] ++ [0]) in A. rewrite !app_assoc in A. apply app_inv_tail, app_inj_tail in A as [<- <-]. split; [reflexivity|]. split; [exact L1|]. cbn [roundT]. unfold sweep. rewrite (W ltac:(discriminate)). reflexivity.
    - exists D1, lo. split; [reflexivity|]. split; [exact Hl|]. cbn [roundT]. unfold sweep. rewrite (pass_side [1] _ _ c1 T ltac:(destruct HT; [left; lia|auto]) U). reflexivity. }
  destruct P as (B1 & lo1 & -> & L1 & W). destruct (IH ltac:(destruct HT; [left; lia|auto]) B1 lo1 L1 eq_refl) as (B' & lo' & E2 & L' & R2). exists B', lo'. split; [exact E2|]. split; [exact L'|].
  intros l n r. rewrite register_jump.zeros_add. eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n _ W)|].
  replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R2.
Qed.
(* Every turn takes 3 off the digit sum. So passes that read nothing lead to one that ends, with the value and the length of the first digits on the stack. *)
Theorem to_end : forall D, Inv D -> D <> [] ->
  exists j D' K, pass_to j 0 D D' /\ dsc [] D' = DEnd K /\ AK K /\ st K = fin D /\ length K = length D /\ Inv D' /\ fin D' = fin D /\ (forall k, tame k D -> bits K /\ settled (k + 2) 0 K).
Proof.
  intro D. remember (dsum D) as m eqn:Hm. revert D Hm. induction m as [m IH] using lt_wf_ind. intros D -> HI Hne.
  pose proof (scan D [] (conj I HI)) as HS. cbn [st length dsum] in HS. fold (fin D) in HS.
  destruct (dsc [] D) as [D1|K|] eqn:ES; [| |contradiction].
  - destruct HS as (I1 & V & L & Drop & T1). assert (N : D1 <> []) by (intros ->; destruct D; [contradiction|discriminate]).
    destruct (IH (dsum D1) ltac:(lia) D1 eq_refl I1 N) as (j & D' & K & R & EK & OK & F & LK & I2 & F2 & SK). exists (S j), D', K.
    split; [apply (passS j 0 0 D D1 D'); [unfold dfull; rewrite ES; reflexivity|exact R]|]. rewrite <- V. repeat (split; [assumption || lia|]). intros k Tk. exact (SK k (T1 k Tk I I)).
  - destruct HS as (OK & F & L & C & SK). exists 0, D, K. split; [constructor|]. repeat (split; [assumption || reflexivity|]). intros k Tk. exact (SK k Tk I I).
Qed.
Lemma pass_trans j c D D1 : pass_to j c D D1 -> forall i a D2, pass_to i a D1 D2 -> pass_to (j + i) (c + a) D D2.
Proof. induction 1 as [D|k c c1 D D1 D2 E R IH]; intros i a D3 Q; [exact Q|]. rewrite <- Nat.add_assoc. exact (passS _ _ _ _ _ _ E (IH _ _ _ Q)). Qed.
(* THE NEXT READ. After some turns a register reads two or four blanks, as its value is 2 or 0 modulo 4, and two more of its digits are tame.
   Only at the value 0 it reads nothing, and then its digits are in form. *)
Theorem next_read D : Inv D -> D <> [] ->
  (fs D = 0%Z /\ exists j D', pass_to j 0 D D' /\ PF D' /\ Inv D' /\ length D' = length D /\ fs D' = 0%Z) \/
  exists j c D', pass_to j c D D' /\ (c = 2 \/ c = 4) /\ ((2 * fs D - Z.of_nat c) mod 4 = 0)%Z /\ Inv D' /\ length D' = length D /\
    (2 * fs D' = 2 * fs D - Z.of_nat c)%Z /\ forall k, tame k D -> tame (k + 2) D' /\ (length D <= k + 2 -> PF D').
Proof.
  intros HI NE. destruct (to_end D HI NE) as (j & D1 & K & R & E & A & F & L & IK & FK & Stl).
  destruct K as [|f K]; [destruct D; [contradiction|discriminate L]|]. assert (N1 : D1 <> []) by (intros ->; discriminate E).
  pose proof (end_bit [] D1 f K N1 E) as F1. pose proof (proj1 (sums D HI)) as P.
  change (0 <= fs D)%Z in P. assert (V : fst (st (f :: K)) = fs D) by (rewrite F; reflexivity).
  cbn [st] in V. unfold digit_sum.step in V. cbn [fst] in V. destruct (Z.eq_dec (fs D) 0) as [Z0|NZ].
  - left. split; [exact Z0|]. exists j, D1. split; [exact R|]. destruct (J_unzip (f :: K) [] (conj A I)) as [I1 I2]. rewrite app_nil_r in I1, I2. cbn [stD] in I2.
    destruct f as [|f]; [|lia]. destruct (read_carry D1 [] _ E IK ltac:(cbn; lia)) as [_ [Bits|Two]]; [|exfalso; change (2 <= fst (fin D1))%Z in Two; rewrite FK in Two; unfold fs in Z0; lia].
    pose proof (dsc_push D1 Bits [] []) as Q. rewrite !app_nil_r, E in Q. injection Q as Q. assert (ED : D1 = rev (0 :: K)) by (rewrite Q, rev_involutive; reflexivity).
    split; [exists K; split; [symmetry; exact Q|]; apply bits_alt; apply Forall_rev in Bits; rewrite <- Q in Bits; exact (Forall_inv_tail Bits)|].
    rewrite ED. split; [exact I1|]. split; [rewrite length_rev; exact L|]. unfold fs. rewrite I2, F. exact Z0.
  - (* the read turns the stack f :: K into 0 :: K1 *)
    right. assert (READ : exists K1 c, dround D1 = Some (rev (0 :: K1), c) /\ (c = 2 \/ c = 4) /\ ((2 * fs D - Z.of_nat c) mod 4 = 0)%Z /\ AK (0 :: K1) /\
      (2 * fst (st (0%nat :: K1)) = 2 * fs D - Z.of_nat c)%Z /\ length K1 = length K /\ forall k, settled (k + 2) 0 (f :: K) -> settled (k + 2) 0 (0 :: K1)).
    { unfold dfull. rewrite E. destruct f as [|[|f]]; [| |lia].
      - destruct K as [|b K]; [cbn [st fst snd] in V; lia|]. pose proof (proj2 (proj1 (Stl 0 (tame0 D)))) as B1. cbn beta iota in B1. exists (S b :: K), 4. rewrite st_end0, F. cbn [fst].
        change (fst (fin D)) with (fs D). do 6 (split; [first [reflexivity|lia|exact (AK_end0 K b A ltac:(rewrite F; change (2 <= fs D)%Z; lia))]|]).
        intros k (S1 & S2 & S3 & S4 & S5). cbn [settled Nat.even]. repeat split; first [exact S5|lia|discriminate].
      - exists K, 2. rewrite (st_end1 K 0), F. cbn [fst]. change (fst (fin D)) with (fs D). do 6 (split; [first [reflexivity|lia|exact (AK_end1 K 0 A)]|]).
        intros k (S1 & S2 & S3). repeat split; [lia|lia|exact S3]. }
    destruct READ as (K1 & c & RD & C & M & A1 & V1 & L1 & SK). destruct (J_unzip (0 :: K1) [] (conj A1 I)) as [I1 I2]. rewrite app_nil_r in I1, I2. cbn [stD] in I2.
    pose proof (pass_trans _ _ _ _ R _ _ _ (passS _ _ _ _ _ _ RD (pass0 _))) as Go. rewrite Nat.add_0_r in Go.
    exists (j + 1), c, (rev (0 :: K1)). split; [exact Go|]. split; [exact C|]. split; [exact M|]. split; [exact I1|].
    split; [rewrite length_rev; cbn [length] in *; lia|]. split; [unfold fs at 1; rewrite I2; exact V1|].
    intros k Tk. destruct (settled_end (k + 2) K1 (SK k (proj2 (Stl k Tk)))) as [T' P']. split; [exact T'|]. intro Q. apply P'. cbn [length] in *. lia.
Qed.
(* So the digits are in form after one read for every two digits. *)
Theorem in_form e : forall k D, tame k D -> length D <= k + 2 * S e -> Inv D -> D <> [] ->
  exists j c D', pass_to j c D D' /\ c <= 4 * S e /\ PF D' /\ Inv D' /\ length D' = length D /\ (2 * fs D' = 2 * fs D - Z.of_nat c)%Z.
Proof.
  induction e as [|e IH]; intros k D T L HI NE; (destruct (next_read D HI NE) as [(Z0 & j & D1 & R & P & I1 & L1 & V)|(j & c & D1 & R & C & _ & I1 & L1 & V & G)];
    [exists j, 0, D1; repeat (split; [first [assumption|lia]|]); lia|destruct (G k T) as [T1 P]]).
  - exists j, c, D1. repeat (split; [first [assumption|lia|apply P; lia]|]). exact V.
  - destruct (IH (k + 2) D1 T1 ltac:(lia) I1 ltac:(intros ->; destruct D; [exact (NE eq_refl)|discriminate L1])) as (i & a & D2 & R2 & A & P2 & I2 & L2 & V2).
    exists (j + i), (c + a), D2. split; [exact (pass_trans _ _ _ _ R _ _ _ R2)|]. repeat (split; [first [assumption|lia]|]). lia.
Qed.
Lemma plo_le y : plo y <= 2. Proof. destruct y; cbn; lia. Qed.
Lemma regV_form X : X <> [] ->
  exists B lo, dg X ++ [0] = B ++ [lo; 0] /\ lo <= 2 /\ (forall Hd, regV Hd X = enc (2 :: Hd ++ B)) /\ vtail X = tailOf lo.
Proof.
  intro HX. destruct (exists_last HX) as (u & y & ->). exists (dg u ++ [phi_ y]), (plo y). unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc, dg_snoc.
  split; [rewrite <- !app_assoc; reflexivity|]. split; [apply plo_le|]. split; reflexivity.
Qed.
Lemma word_at v T Hd H2 B lo W : W <> [] -> bodyD v B lo = H2 ++ dg W ++ [0] ->
  enc (2 :: Hd ++ B) = rin v (Hd ++ H2) W /\ tipD v T lo = tin v T W.
Proof.
  intros NE E. destruct v; cbn [bodyD tipD rin tin] in *.
  - destruct (regV_form W NE) as (B' & lo' & ED & _ & EV & ET). rewrite ED in E.
    change (B ++ [lo] ++ [0] = H2 ++ B' ++ [lo'] ++ [0]) in E. rewrite !app_assoc in E.
    apply app_inv_tail, app_inj_tail in E as [-> ->]. rewrite app_assoc. split; symmetry; auto.
  - subst B. unfold regP. cbn [app]. rewrite <- !app_assoc. split; reflexivity.
Qed.
(* THE END OF EVERY CONTACT. The digits D behind a head Hd become a word again. If their number is odd (w = 0), the head stays as it is.
   If it is even (w = 1), no head stood in front of them, and the first digit becomes the head. *)
Theorem finish v T Hd B lo q w : let D := bodyD v B lo in T = tE \/ T = t1 -> lo <= 2 -> hok Hd = true -> length Hd + w <= 1 -> 1 <= q ->
  Inv D -> length D = 2 * q + 1 + w ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' = length Hd + w /\ (w = 0 -> Hd' = Hd) /\ okG Z /\ length Z = q /\
    (Eh Hd' Z + Z.of_nat c = 2 * fs D - (hv Hd + Z.of_nat w) * p4 (S q))%Z /\ c <= 8 * q + 4 /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (rin v Hd' Z) (tc (tin v T Z) *> r).
Proof.
  intros D HT Hl HH LH Q HI L. destruct (in_form q 0 D (tame0 D) ltac:(lia) HI ltac:(intros E; rewrite E in L; cbn [length] in L; lia)) as (k1 & c1 & D' & R & C1 & P & I' & L' & V).
  destruct (passes_run v T Hd (hok_le Hd HH) _ _ _ _ R (or_intror HT) B lo Hl eq_refl) as (B' & lo' & ED & _ & R1).
  destruct (PF_form D' P) as (H2 & W & EW & L1 & L2). assert (LW : length W = q /\ length H2 = w) by lia. destruct LW as [LW LW2].
  assert (NE : W <> []) by (intros ->; cbn in LW; lia). rewrite EW in I', V. pose proof (proj1 (sums _ I')) as FP. change (0 <= fs (H2 ++ dg W ++ [0%nat]))%Z in FP.
  assert (O2 : hok H2 = true).
  { destruct H2 as [|h [|? ?]]; cbn [length] in LW2; [reflexivity| |lia]. unfold Inv in I'. cbn [app AD fst] in I'. pose proof (hf_spec h). apply Nat.leb_le. lia. }
  pose proof (hok_cases H2 O2) as F1. pose proof (head_sums H2 W O2) as F2. fold (fs (H2 ++ dg W ++ [0%nat])) in F2. rewrite LW, LW2, <- fourS in F2. set (a := match H2 with [0] => true | _ => false end).
  destruct (word_settles v T (Hd ++ H2) a W ltac:(apply Forall_app; split; [exact (hok_le Hd HH)|destruct F1 as [->|[->| ->]]; repeat constructor])
    ltac:(destruct F1 as [->|[->| ->]]; [discriminate|cbn [length] in LW2; destruct Hd; [reflexivity|cbn [length] in LH; lia]|discriminate])
    ltac:(destruct v; [exact NE|exact HT]) NE ltac:(subst w; destruct F1 as [->|[->| ->]]; cbn [hv length] in F2; first [discriminate|intros _; lia]))
    as (c2 & Z & k & c & HC & A1 & A3 & A4 & A5 & A6 & R2).
  assert (G : hok (hdc c2 (Hd ++ H2)) = true /\ length (hdc c2 (Hd ++ H2)) = length Hd + w /\ (w = 0 -> hdc c2 (Hd ++ H2) = Hd) /\
    hv (hdc c2 (Hd ++ H2)) = (hv Hd + hv H2 + b2z c2)%Z).
  { subst w a. destruct F1 as [->|[->| ->]]; cbn [length] in *; [|destruct Hd; [|cbn [length] in LH; lia]..]; destruct c2; try discriminate (HC eq_refl);
      cbn [hdc app length hv b2z hok]; rewrite ?app_nil_r; repeat split; first [assumption|lia|discriminate]. }
  destruct G as (G1 & G2 & G3 & G4). exists (hdc c2 (Hd ++ H2)), Z, (k1 + k), (c1 + c).
  repeat (split; [first [assumption|lia]|]). split; [unfold Eh; rewrite G4, A3, LW; rewrite LW in A4; lia|]. split; [lia|].
  intros l n r. rewrite register_jump.zeros_add. eapply evstep_trans; [apply R1|].
  destruct (word_at v T Hd H2 B' lo' W NE ltac:(rewrite <- ED; exact EW)) as [-> ->].
  replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. apply R2.
Qed.
Ltac hfs := change (hf 0) with 0%Z in *; change (hf 1) with 0%Z in *; change (hf 2) with 1%Z in *; change (hf 3) with 1%Z in *; change (hf 7) with 3%Z in *; change (hf 8) with 4%Z in *.
(* The digits F behind the stack K after a contact: Inv and the sums, from the stack K0 which stays; K is K0 or one digit on K0. *)
Ltac dig K0 K F := rewrite <- ?app_assoc; cbn [app AK st] in *; let E := fresh in destruct (st K0) as [s t] eqn:E; unfold digit_sum.step in *; cbn [fst snd] in *;
  let I1 := fresh in let I2 := fresh in destruct (J_unzip K F) as [I1 I2];
  [split; [cbn [AK]; rewrite ?E; cbn [fst]; hfs; first [tauto|split; [lia|tauto]]|cbn [st]; rewrite E; cbn [AD]; unfold digit_sum.step; cbn [fst snd]; hfs; repeat split; lia]|];
  split; [exact I1|]; unfold fs; rewrite I2; cbn [st]; rewrite E; cbn [stD]; unfold digit_sum.step; cbn [fst snd]; first [lia|f_equal; lia].
(* The digits F behind a register that stays as it is *)
Lemma digits_app A F : Inv A -> AD (fin A) F -> Inv (A ++ F) /\ fs (A ++ F) = fst (stD (fin A) F).
Proof. intros HA HF. unfold Inv, fs, fin in *. rewrite stD_app. split; [apply AD_app; split; assumption|reflexivity]. Qed.
Lemma vend_s lo l Ks Kc L R : Vend lo l Ks Kc -> CBr L (stkL Ks) [] (tc (tailOf lo) *> R) -[tm]->* CBr L (stkL Kc) [] (tc (tailOf l) *> R).
Proof.
  intros [[-> ->]|(-> & -> & pp & K & -> & ->)]; [apply evstep_refl|]. change (tc (tailOf 2) *> R) with ([S0;S0] *> (tc (tailOf 0) *> R)).
  change (stkL (0 :: pp :: K)) with (2 :: (2 + pp) :: stkL K). apply st_merge_end.
Qed.
(* The digits pushed by the end word come back above the stack. *)
Lemma push_run K p Dr l m r :
  CHr (base l m) (stkL K) (repeat Tp p ++ T1 :: enc Dr) r -[tm]->* cfgR l m (enc (2 :: rev K ++ p :: Dr)) r.
Proof. pose proof (walk_back (K ++ [1]) p Dr (base l m) r) as Q. rewrite rev_app_distr in Q. exact Q. Qed.
(* With 2d blanks before either end word, d = 1 increments the first
   stack digit and d = 0 leaves the stack unchanged. *)
Definition gap_tail d (K : list nat) :=
  match d, K with 1, b :: K' => S b :: K' | _, _ => K end.
Lemma even_gap d K l R : d <= 1 -> (d = 1 -> K <> []) ->
  CBr l (stkL (0 :: K)) [] (tc t1 *> [S0]^^(2 * d) *> R) -[tm]->* CBr l (stkL (d :: gap_tail d K)) [] (tc t1 *> R).
Proof.
  intros H NE. destruct d as [|[|d]]; [apply evstep_refl| |lia]. destruct K; [contradiction (NE eq_refl eq_refl)|apply st_merge1].
Qed.
(* The contact of an object behind 2d blanks: Dg are the digits pushed on the stack, p and Dr the digits in front of them, beh the tape left behind.
   With them the contact alone, run for any stack, gives the new digits of the register. *)
Lemma even_touch d K D (obj beh : side -> side) Dg p Dr : d <= 1 -> (d = 1 -> K <> []) -> dsc [] D = DEnd (0 :: K) ->
  (forall L l r, CBr l (stkL (d :: L)) [] (tc t1 *> obj r) -[tm]->* CHr l (stkL (Dg ++ L)) (repeat Tp p ++ T1 :: enc Dr) (beh r)) ->
  forall l n r, cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^(2 * d) *> obj r) -[tm]->+
    cfgR l (3 + n) (enc (2 :: rev (gap_tail d K) ++ rev Dg ++ p :: Dr)) (beh r).
Proof.
  intros G NE ES Contact l n r. apply (touch_walk _ _ _ _ _ _ ES). eapply evstep_trans; [exact (even_gap d K _ _ G NE)|].
  eapply evstep_trans; [apply Contact|]. rewrite app_assoc, <- rev_app_distr. apply push_run.
Qed.
End digit_repair.

Module touch_word.
Import machine_rules sweep_round register_round digit_pass digit_repair sweep_tape register_jump train_left frozen_word contact_two_die.
Local Open Scope nat_scope.
(* One touch of an object gives the new register.
   Touches T T' aft obj beh N : one touch of the object: the digits become `aft`, the side T becomes T', N blanks and `beh` stand behind. *)
Definition Touches (T T' : tailT) (aft : list nat -> list nat) (obj beh : side -> side) (N : nat) : Prop := forall D K l n r, K <> [] -> dsc [] D = DEnd (0 :: K) ->
  cfgR l n (enc (2 :: D)) (tc T *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: aft K)) (tc T' *> [S0]^^N *> beh r).
(* A register touches any object, for every residue g of the blank in front of it.
   A word that lives once is touched on the side tE at every residue g <= 3 (touch_wakes, aftE), on the side t1 at 1 and 3, g = 1 + 2 c
   (touch_dies, aft1), where it dies in one life of the small register. *)
(* the side tE: the blank g = c or 2 + c *)
Definition aftE (g : nat) (K : list nat) : list nat := match g with
  | 0 | 1 => rev K ++ [0; g]
  | S (S c) => match K with [] => [] | b :: K3 => rev (S b :: K3) ++ [1; c] end end.
Lemma touch_wakes g Y far beh N : g <= 3 -> OneLife Y far beh N -> Touches tE tE (aftE g) (fun r => [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh N.
Proof.
  intros Hg W D K l n r NE HS. apply (touch_walk _ _ _ _ _ _ HS).
  assert (C : g <= 1 \/ exists c, g = 2 + c /\ c <= 1) by (destruct (le_lt_dec g 1); [left; assumption|right; exists (g - 2); lia]).
  destruct C as [C|(c & -> & C)].
  - rewrite stkL_stk. eapply evstep_trans; [apply (life_wakes ([S0]^^g) g Y far beh N (base l (3 + n)) (1 :: rev (0 :: K)) r); [destruct g as [|[|g]]; [cbn; auto..|lia]|exact W]|].
    replace (aftE g K) with (rev (0 :: K) ++ [g]) by (cbn [rev]; rewrite <- app_assoc; destruct g as [|[|g']]; [reflexivity|reflexivity|lia]). apply evstep_refl.
  - destruct K as [|b K3]; [congruence|]. cbn [aftE Nat.add].
    change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
    eapply evstep_trans; [apply st_merge_end|].
    change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (life_wakes ([S0]^^c) c Y far beh N (base l (3 + n)) (1 :: rev (1 :: S b :: K3)) r); [destruct c as [|[|c]]; [cbn; auto..|lia]|exact W]|].
    cbn [inc_head app rev]. rewrite <- !app_assoc. apply evstep_refl.
Qed.
Lemma frozen_life p N g : 1 <= p -> N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  let far := fun r => [S0]^^(N + g) *> r in let beh := fun r => train Short p g r in
  OneLife (fzr p) far beh (6 * Lp p).
Proof.
  intros Hp HN. apply (first_life false tE p 0 _ tE N _ g (or_introl eq_refl) (le_S _ _ (le_n 0)) Hp
    (f_equal2 pair (eq_sym (fzr_eq p)) eq_refl)); cbn [closing tlen tc length]; lia.
Qed.
Definition aft1 (c : nat) (K : list nat) : list nat := rev (gap_tail c K) ++ [7 + c; 0].
Lemma stack_dies c Y far beh N D l m r : c <= 1 -> 6 <= N -> OneLife Y far beh N -> D <> [] ->
  CBr (base l m) (2 + c :: stk D) [] ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l m (enc (inc_head D ++ [7 + c; 0])) (tc t1 *> [S0]^^(N - 6) *> beh r).
Proof.
  intros Hc HN W HD. unfold CBr. cbn [rs].
  eapply evstep_trans; [apply tail_erase|].
  eapply evstep_trans; [exact (life_wakes [S0] 1 Y far beh N (ls (base l m) (2 + c :: stk D) <* [S0]) [] r ltac:(cbn; auto) W)|].
  assert (E1 : CHr (ls (base l m) (2 + c :: stk D) <* [S0]) [] (enc [2]) ([S0]^^N *> beh r) = cfgR (ls (base l m) (stk D)) (2 + c) (enc [2]) ([S0]^^6 *> [S0]^^(N - 6) *> beh r)).
  { unfold cfgR, CHr. rewrite <- zeros_add. replace (6 + (N - 6)) with N by lia. reflexivity. }
  change (enc (inc_head ([] ++ [1]))) with (enc [2]). rewrite E1. eapply evstep_trans; [exact (two_die (base l m) (stk D) (2 + c) _)|].
  pose proof (walk_back (rev D) (7 + c) [0] (base l m) (tc t1 *> [S0]^^(N - 6) *> beh r)) as Q. rewrite sk_stk, rev_involutive, inc_head_app in Q by exact HD.
  destruct c as [|[|c]]; [exact Q|exact Q|lia].
Qed.
Lemma touch_dies c Y far beh N : c <= 1 -> 6 <= N -> OneLife Y far beh N -> Touches t1 t1 (aft1 c) (fun r => [S0]^^(1 + 2 * c) *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh (N - 6).
Proof.
  intros Hc HN W D K l n r NE HS. apply (touch_walk _ _ _ _ _ _ HS). replace (1 + 2 * c) with (2 * c + 1) by lia. rewrite register_jump.zeros_add.
  eapply evstep_trans; [exact (even_gap c K _ _ Hc (fun _ => NE))|].
  change (stkL (c :: gap_tail c K)) with (2 + c :: stkL (gap_tail c K)). rewrite stkL_stk.
  exact (stack_dies c Y far beh N (1 :: rev (gap_tail c K)) l (3 + n) r Hc HN W ltac:(discriminate)).
Qed.
End touch_word.
