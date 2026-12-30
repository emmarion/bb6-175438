(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds r_to_t_count.
From L3 Require lin3s7_blk lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d28_climb.
Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame.
Definition CanonC (P : nat) (e : Z) : Prop :=
  forall s, 1 <= s <= 2 * Lp P -> (0 <= UO P t1 s + e < 4)%Z ->
    roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
    exists s2, s2 <= 2 * Lp (S P) /\
      mk1 (enc (phiO P s)) (Z.to_nat (UO P t1 s + e)) = Some (enc (phiO (S P) s2), t1, 4).
Definition cstep (P : nat) (e : Z) (H : nat) : Z := (4 * e + Z.of_nat H - beta (FO P t1))%Z.
Fixpoint ClimbOK (P : nat) (e : Z) (Hs : list nat) : Prop :=
  match Hs with
  | [] => True
  | H :: Hs' => (e < 0)%Z /\ Z.even e = true /\ CanonC P e /\ 4 <= H /\ ClimbOK (S P) (cstep P e H) Hs'
  end.
Fixpoint clast (P : nat) (e : Z) (Hs : list nat) : Z :=
  match Hs with [] => e | H :: Hs' => clast (S P) (cstep P e H) Hs' end.
End lin3d28_climb.

Module lin3d20_eA.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d16_epk lin3d16_seeds
 lin3d18_frame lin3d18_late lin3d18_even lin3s7_blk.
Lemma Lp_shift j q : Lp q + 4 * j <= Lp (j + q).
Proof.
  induction j as [|j IH]; [cbn; lia|]. replace (S j + q) with (S (j + q)) by lia. cbn [Lp].
  pose proof (Lp_pos (j + q)). lia.
Qed.
Theorem blk_Drun j : forall q rho, rho < Lp q -> blk (j + q) (j + rho) = repeat pD j ++ blk q rho.
Proof.
  induction j as [|j IH]; intros q rho Hr; [reflexivity|].
  replace (S j + q) with (S (j + q)) by lia. pose proof (Lp_shift j q).
  rewrite (blkS_D (j + q) (S j + rho)) by lia. replace (S j + rho - 1) with (j + rho) by lia.
  rewrite (IH q rho Hr). reflexivity.
Qed.
Lemma pk_ge n : 13 <= pk n.
Proof. destruct n; cbn [pk]; [lia|]. pose proof (Lp_pos n). lia. Qed.
Lemma dsum_repC k : dsum (dg (repeat pC k)) = 0.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. exact IH. Qed.
Theorem contact_unique P s s' : 1 <= s -> 1 <= s' -> s <= 2 * Lp P -> s' <= 2 * Lp P ->
  UO P t1 s = UO P t1 s' -> (UO P t1 (s - 1) < UO P t1 s)%Z -> (UO P t1 (s' - 1) < UO P t1 s')%Z -> s = s'.
Proof.
  intros H1 H2 H3 H4 HE Hs Hs'.
  destruct (Nat.lt_total s s') as [Hlt | [Heq | Hgt]]; [| exact Heq |].
  - pose proof (UO_mono P s (s' - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (UO_mono P s' (s - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
(* In every use of the A marker, P = pk (S m). Its incoming word is
   D^j A C^m C. All pairs before the last C contain only bits. *)
Lemma A_word m : let P := pk (S m) in
  exists s w, 1 <= s <= Lp P /\ UO P t1 s = (1 - eAk (S m))%Z /\
    NF w /\ phiO P s = 2 :: 1 :: dg (w ++ [pC]) ++ [0].
Proof.
  intro P. set (j := P - S (S m)).
  assert (J : j + S (S m) = P) by (unfold j, P; cbn [pk]; pose proof (Lp_ge4 m); lia).
  set (r := 3 * Lp (S m) + 2 + cz (S m)).
  assert (C : 3 * cz (S m) = Lp (S m) + 2 * m + 1)
    by (pose proof (cz_Z (S m)); pose proof (Lp_Z (S m)); lia).
  assert (R : r < Lp (S (S m)))
    by (unfold r; change (Lp (S (S m))) with (4 * Lp (S m) + 1); pose proof (Lp_ge4 (S m)); lia).
  set (s := j + r + 1).
  assert (Hs : 1 <= s <= Lp P) by (pose proof (Lp_shift j (S (S m))) as L; rewrite J in L; unfold s; lia).
  assert (B : blk P (s - 1) = repeat pD j ++ pA :: repeat pC (S m)).
  { replace (s - 1) with (j + r) by (unfold s; lia).
    rewrite <- J at 1. rewrite blk_Drun by exact R. unfold r. rewrite blkS_A by lia.
    replace (3 * Lp (S m) + 2 + cz (S m) - 3 * Lp (S m) - 2) with (cz (S m)) by lia.
    rewrite (proj2 (blk_cz (S m))). reflexivity. }
  exists s, (repeat pD j ++ pA :: repeat pC m). split; [exact Hs|]. split.
  - rewrite U_low, B by exact Hs. rewrite dsum_dg_app, dsum_rep_pD.
    cbn [dg pdig app dsum]. rewrite dsum_repC.
    pose proof (e_pkn (S m)) as E. cbn [Nat.eqb] in E. unfold lin3d14_kappa.e in E. fold P in E.
    destruct (level_closed m) as (_ & _ & _ & A & _). rewrite A.
    assert (K : P = 46 * Lp m + 13) by reflexivity.
    unfold s, r. change (Lp (S m)) with (4 * Lp m + 1) in *. lia.
  - split.
    + apply NF_app. split; [apply NF_rep; reflexivity|]. constructor; [reflexivity|apply NF_rep; reflexivity].
    + unfold phiO. rewrite (proj2 (Nat.eqb_neq _ 0)) by lia. rewrite (proj2 (Nat.leb_le _ _)) by lia.
      rewrite B, <- app_assoc. cbn [app]. rewrite <- repeat_cons. reflexivity.
Qed.
(* With a one-cell gap the marker replaces the ordinary reading C -> D.
   The next round finishes the suffix BD. The prefix is unchanged. *)
Lemma A_marker w : NF w ->
  let X := enc (2 :: 1 :: dg (w ++ [pC]) ++ [0]) in
  let Y := enc (2 :: 1 :: dg w ++ [0;0;2;0;0]) in
  roundT X t1 = Some (enc (2 :: 1 :: dg (w ++ [pD]) ++ [0]), t1, 4) /\
  mk1 X 1 = Some (Y, t1, 4) /\
  roundT Y t1 = Some (enc (2 :: 1 :: dg (w ++ [pB;pD]) ++ [0]), t1, 4).
Proof.
  intro H. cbv zeta. rewrite !dg_app, <- !app_assoc.
  assert (P : forall R, sweepE [3] (T1 :: enc (dg w) ++ R) = sweepE (stk (1 :: 1 :: dg w)) R).
  { intro R. change (T1 :: enc (dg w) ++ R) with (enc (1 :: dg w) ++ R).
    change [3] with (stk [1]). apply sw01. constructor; [lia|apply dg_le1; exact H]. }
  cbn [enc dt repeat app]. rewrite !enc_app. cbv [roundT rest mk1 mcontact]. rewrite !P.
  cbn [enc dt repeat app dg pdig sweepE endT mend walk Nat.leb Nat.eqb Nat.sub andb wstep tl0 nz].
  rewrite !walk_stk by (discriminate || reflexivity). repeat split.
Qed.
Lemma Vz_NF w : NF w -> (Z.of_nat (length w) <= Vz w)%Z.
Proof.
  induction 1 as [|x w Hx _ IH]; [reflexivity|].
  destruct x; cbn [nfz] in Hx; try discriminate; cbn [length Vz baseZ]; lia.
Qed.
Theorem A_landing m : let P := pk (S m) in
  exists s Y s2 u, 1 <= s <= 2 * Lp P /\ UO P t1 s = (1 - eAk (S m))%Z /\
    roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) /\
    mk1 (enc (phiO P s)) 1 = Some (Y, t1, 4) /\
    iterC (S (S P)) Y t1 = Some (enc (phiO (S P) s2), t1, u) /\ s2 <= 2 * Lp (S P).
Proof.
  intro P. destruct (A_word m) as (s & w & Hs & U & F & X). fold P in Hs, U, X.
  pose proof (len_phiO P s) as L. rewrite X in L. cbn [length] in L. rewrite length_app, dg_len', length_app in L.
  assert (W : length (w ++ [pB;pD]) = S P) by (rewrite length_app; cbn [length] in *; lia).
  destruct (A_marker w F) as (R & M & B).
  destruct (conjO P s t1 (or_intror eq_refl) ltac:(lia)) as [c C].
  assert (c = 4) by (rewrite X, R in C; congruence). subst c.
  assert (V : NF (w ++ [pB;pD])) by (apply NF_app; split; [exact F|repeat constructor]).
  destruct (odd_entry_t1 1 _ ltac:(lia) (or_intror (Vz_NF _ V))) as (s2 & u & S2 & I).
  rewrite W in S2, I. exists s. eexists. exists s2, (4 + u).
  split; [lia|]. split; [exact U|]. split; [exact C|]. rewrite X.
  split; [exact M|]. split; [|lia]. rewrite iterC_S, B, I. reflexivity.
Qed.
End lin3d20_eA.

Module lin3d32_rho.
Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late lin3d18_even lin3d20_eA lin3d28_climb.
Import lin3s7_blk.
(* okGS gives the unused part of a block. Its index is the complement of that slack. *)
Definition rhoT (w : list ps) : option (Z * Z) :=
  match okGS w with
  | Some (l, s) => Some (Z.of_N (l - s - 1), Z.of_N l)
  | None => None
  end.
Theorem rhoT_spec : forall w r l, rhoT w = Some (r, l) ->
  l = Z.of_nat (Lp (length w)) /\ (0 <= r < l)%Z /\ blk (length w) (Z.to_nat r) = w.
Proof.
  intros w r l H. unfold rhoT in H. destruct (okGS w) as [[L s]|] eqn:E; [|discriminate].
  injection H as <- <-. destruct (okGS_ok _ _ _ E) as (G & _ & EL & ES).
  destruct (okG_blk _ G) as (_ & B & A). pose proof (LpN_eq (length w)).
  split; [lia|]. split; [lia|]. rewrite <- blkN_eq.
  replace (N.of_nat (Z.to_nat (Z.of_N (L - s - 1)))) with (idx w) by lia. exact A.
Qed.
Definition sOf (P h : nat) (r : Z) : nat := if h =? 1 then Z.to_nat r + 1 else Z.to_nat r + Lp P + 1.
Lemma phiO_sOf P h w r l : rhoT w = Some (r, l) -> length w = P -> h <= 1 ->
  1 <= sOf P h r <= 2 * Lp P /\ phiO P (sOf P h r) = 2 :: h :: dg w ++ [0].
Proof.
  intros H HL Hh. destruct (rhoT_spec w r l H) as (Hl & Hr & Hb). rewrite HL in Hl, Hb.
  replace (sOf P h r) with (sof P h (Z.to_nat r)) by (destruct h as [|[|h]]; [reflexivity|reflexivity|lia]).
  rewrite phiO_hw, odd_codes by lia. rewrite Hb. split; [unfold sof; destruct (h =? 0); lia|reflexivity].
Qed.
Definition c1 (P : nat) : Z := UO P t1 (S P).
Lemma dsum_phiO_SP P : dsum (phiO P (S P)) = 3 + P.
Proof.
  pose proof (Lp_ge P). unfold phiO. replace (S P =? 0) with false by reflexivity.
  replace (S P <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  replace (S P - 1) with P by lia. rewrite blk_full.
  cbn [dsum]. rewrite dsum_app, dsum_rep_pD. cbn [dsum]. lia.
Qed.
Definition Ud (P h : nat) (w : list ps) (r l : Z) : Z :=
  (3 * r + (if Nat.eqb h 0 then 3 * l else 0) - 2 * Z.of_nat P + 1 - Z.of_nat h - Z.of_nat (dsum (dg w)))%Z.
Theorem Ud_formula P h w r l : rhoT w = Some (r, l) -> length w = P -> h <= 1 ->
  (UO P t1 (sOf P h r) - c1 P = Ud P h w r l)%Z.
Proof.
  intros H HL Hh. destruct (phiO_sOf P h w r l H HL Hh) as (Hs & HX).
  destruct (rhoT_spec w r l H) as (Hl & Hr & _). rewrite HL in Hl.
  pose proof (Lp_ge P) as HLp. unfold c1.
  rewrite (UO_formula P (sOf P h r)) by lia. rewrite (UO_formula P (S P)) by lia.
  rewrite dsum_phiO_SP, HX. cbn [dsum]. rewrite dsum_app. cbn [dsum].
  unfold Ud, sOf. destruct (Nat.eqb_spec h 1) as [->|Hh1].
  - cbn [Nat.eqb]. lia.
  - assert (h = 0) by lia. subst h. cbn [Nat.eqb]. lia.
Qed.
Definition hasBp (w : list ps) : bool := existsb (fun x => match x with pBp => true | _ => false end) w.
Lemma hasBp_false w : hasBp w = false -> ~ In pBp w.
Proof.
  unfold hasBp. intros H Hi.
  assert (E : existsb (fun x => match x with pBp => true | _ => false end) w = true)
    by (apply existsb_exists; exists pBp; split; [exact Hi | reflexivity]).
  rewrite H in E. discriminate.
Qed.
Lemma rnd_end w : ~ In pBp w -> snd (rnd w) = true.
Proof.
  apply rndc_end.
Qed.
Lemma end_round P s h w : phiO P s = 2 :: h :: dg w ++ [0] -> h <= 1 -> 1 <= s <= 2 * Lp P -> ~ In pBp w ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4).
Proof.
  intros HX Hh Hs Hb.
  destruct (conjO P s t1 (or_intror eq_refl) Hs) as [c Hc].
  pose proof (bridge [h] w t1 ltac:(constructor; [lia | constructor]) (or_intror eq_refl)) as HB.
  pose proof (rnd_end w Hb) as He.
  destruct (rnd w) as [[w' c'] e'] eqn:Er. cbn [snd] in He. subst e'.
  cbn [app] in HB. rewrite <- HX in HB. rewrite HB in Hc. inversion Hc; subst. rewrite HB. reflexivity.
Qed.
Lemma contact_g0 P s h w : phiO P s = 2 :: h :: dg w ++ [0] -> h <= 1 ->
  mk1 (enc (phiO P s)) 0 =
  let '(w', c, e) := rnd (w ++ [pC]) in Some (enc (addLast c [2; h] ++ dg w' ++ [0]), t1, if e then 4 else 0).
Proof.
  intros HX Hh. cbn [mk1]. rewrite HX, <- enc_X00.
  pose proof (bridge [h] (w ++ [pC]) t1 ltac:(constructor; [lia | constructor]) (or_intror eq_refl)) as HB.
  cbn [app] in HB. exact HB.
Qed.
Lemma contact_g2 P s h w : phiO P s = 2 :: h :: dg w ++ [0] -> h <= 1 ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  mk1 (enc (phiO P s)) 2 =
  let '(w', c, e) := rnd (w ++ [pDp]) in Some (enc (addLast c [2; h] ++ dg w' ++ [0]), t1, if e then 4 else 0).
Proof.
  intros HX Hh HR. destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HW & HsW).
  cbn [mk1]. rewrite HX in HW |- *.
  pose proof (lin3c3_train.t1_g2_pair [h] w W (2 :: K) ltac:(cbn [app]; exact HW) HsW) as E2.
  cbn [app] in E2. rewrite E2.
  pose proof (bridge [h] (w ++ [pDp]) t1 ltac:(constructor; [lia | constructor]) (or_intror eq_refl)) as HB.
  cbn [app] in HB. exact HB.
Qed.
Definition contactChk (P : nat) (f : Z) (h : nat) (w : list ps) : bool :=
  match rhoT w with
  | None => false
  | Some (r, l) =>
      (length w =? P) && (h <=? 1) && negb (hasBp w) &&
      ((Ud P h w r l + f =? 0)%Z || (Ud P h w r l + f =? 2)%Z)
  end.
Definition gapOf (P : nat) (f : Z) (h : nat) (w : list ps) : nat :=
  match rhoT w with None => 0 | Some (r, l) => Z.to_nat (Ud P h w r l + f) end.
Definition outW (h : nat) (w : list ps) (g : nat) : option (nat * list ps) :=
  let '(w', c, e) := rnd (w ++ [if g =? 0 then pC else pDp]) in
  let h' := if c then S h else h in
  match andb e (Nat.leb h' 1), rhoT w' with
  | true, Some _ => Some (h', w')
  | _, _ => None
  end.
Lemma addLast_2h c h : addLast c [2; h] = [2; if c then S h else h].
Proof. destruct c; reflexivity. Qed.
Theorem contact_is_cand P e h w s : contactChk P (e + c1 P) h w = true ->
  1 <= s <= 2 * Lp P -> (0 <= UO P t1 s + e < 4)%Z ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  exists r l, rhoT w = Some (r, l) /\ s = sOf P h r /\ phiO P s = 2 :: h :: dg w ++ [0] /\
    Z.of_nat (gapOf P (e + c1 P) h w) = (UO P t1 s + e)%Z.
Proof.
  intros HC Hs HU HR. unfold contactChk in HC. destruct (rhoT w) as [[r l]|] eqn:Hw; [|discriminate].
  apply andb_prop in HC as [HC Hg]. apply andb_prop in HC as [HC Hb]. apply andb_prop in HC as [HL Hh].
  apply Nat.eqb_eq in HL. apply Nat.leb_le in Hh. apply Bool.negb_true_iff in Hb. apply hasBp_false in Hb.
  destruct (phiO_sOf P h w r l Hw HL Hh) as (Hs' & HX).
  pose proof (Ud_formula P h w r l Hw HL Hh) as HUd.
  assert (HR' := end_round P (sOf P h r) h w HX Hh Hs' Hb).
  destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k1 Hk1].
  destruct (Ul_phiO_mod4 P t1 (sOf P h r) (or_intror eq_refl) ltac:(lia)) as [k2 Hk2].
  assert (EU : UO P t1 s = UO P t1 (sOf P h r)).
  { apply Bool.orb_true_iff in Hg as [Hg|Hg]; apply Z.eqb_eq in Hg; lia. }
  assert (Hd1 : (UO P t1 (s - 1) < UO P t1 s)%Z) by (unfold UO; rewrite (Ul_round _ _ _ _ _ _ HR); lia).
  assert (Hd2 : (UO P t1 (sOf P h r - 1) < UO P t1 (sOf P h r))%Z)
    by (unfold UO; rewrite (Ul_round _ _ _ _ _ _ HR'); lia).
  pose proof (contact_unique P s (sOf P h r) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) EU Hd1 Hd2) as Es.
  exists r, l. split; [reflexivity|]. split; [exact Es|]. split; [rewrite Es; exact HX|].
  unfold gapOf. rewrite Hw. rewrite Z2Nat.id by (apply Bool.orb_true_iff in Hg as [Hg|Hg]; apply Z.eqb_eq in Hg; lia).
  rewrite Es. lia.
Qed.
Theorem canonC_chk P e h w h' w' : contactChk P (e + c1 P) h w = true ->
  outW h w (gapOf P (e + c1 P) h w) = Some (h', w') -> CanonC P e.
Proof.
  intros HC HO s Hs HU HR.
  destruct (contact_is_cand P e h w s HC Hs HU HR) as (r & l & Hw & Es & HX & Hg).
  assert (Hh : h <= 1).
  { unfold contactChk in HC. rewrite Hw in HC. apply andb_prop in HC as [HC _]. apply andb_prop in HC as [HC _].
    apply andb_prop in HC as [_ Hh]. apply Nat.leb_le in Hh. exact Hh. }
  assert (HL : length w = P).
  { unfold contactChk in HC. rewrite Hw in HC. apply andb_prop in HC as [HC _]. apply andb_prop in HC as [HC _].
    apply andb_prop in HC as [HL _]. apply Nat.eqb_eq in HL. exact HL. }
  assert (Hg02 : gapOf P (e + c1 P) h w = 0 \/ gapOf P (e + c1 P) h w = 2).
  { unfold contactChk in HC. rewrite Hw in HC. apply andb_prop in HC as [_ Hg2]. unfold gapOf. rewrite Hw.
    apply Bool.orb_true_iff in Hg2 as [Hg2|Hg2]; apply Z.eqb_eq in Hg2; rewrite Hg2; [left|right]; reflexivity. }
  replace (Z.to_nat (UO P t1 s + e)) with (gapOf P (e + c1 P) h w) by lia.
  unfold outW in HO.
  assert (HM : mk1 (enc (phiO P s)) (gapOf P (e + c1 P) h w) =
    let '(w2, c, e2) := rnd (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp]) in
      Some (enc (addLast c [2; h] ++ dg w2 ++ [0]), t1, if e2 then 4 else 0)).
  { destruct Hg02 as [E|E]; rewrite E; cbn [Nat.eqb].
    - exact (contact_g0 P s h w HX Hh).
    - exact (contact_g2 P s h w HX Hh HR). }
  rewrite HM. destruct (rnd (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])) as [[w2 c] e2] eqn:Er.
  destruct e2; [|discriminate]. cbn [andb] in HO.
  destruct (Nat.leb_spec (if c then S h else h) 1) as [Hh2|Hh2]; [|discriminate].
  destruct (rhoT w2) as [[r2 l2]|] eqn:Hw2; [|discriminate]. inversion HO; subst h' w'.
  assert (HL2 : length w2 = S P).
  { pose proof (lin3c1_entry.r1_len (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])) as Hlen.
    unfold lin3c1_entry.r1 in Hlen.
    rewrite Er in Hlen. cbn [fst] in Hlen. rewrite Hlen, length_app, HL. cbn. lia. }
  destruct (phiO_sOf (S P) (if c then S h else h) w2 r2 l2 Hw2 HL2 Hh2) as (Hs2 & HX2).
  exists (sOf (S P) (if c then S h else h) r2). split; [lia|].
  rewrite HX2, addLast_2h. reflexivity.
Qed.
End lin3d32_rho.

Module lin3d32_climb.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_late lin3d28_climb lin3d32_rho.
Lemma c1_formula P : 1 <= P -> c1 P = (2 * Z.of_nat P + Z.of_nat (SW P) + 4)%Z.
Proof. intro HP. unfold c1. rewrite (U_P1 P HP), (U_P P HP). unfold e. lia. Qed.
Lemma c1_ge P : 1 <= P -> (2 * Z.of_nat P + 4 <= c1 P)%Z.
Proof. intro HP. rewrite (c1_formula P HP). lia. Qed.
Lemma c1_mod4 P : (c1 P mod 4 = 0)%Z.
Proof.
  pose proof (Lp_ge P). destruct (Ul_phiO_mod4 P t1 (S P) (or_intror eq_refl) ltac:(lia)) as [k Hk].
  unfold c1. rewrite Hk. rewrite Z.mul_comm, Z_mod_mult. reflexivity.
Qed.
Theorem beta_c1 P : 1 <= P -> beta (FO P t1) = (c1 (S P) - 4 * c1 P + 4)%Z.
Proof.
  intro HP. rewrite (beta_FO P t1 (or_intror eq_refl)), (c1_formula P HP), (c1_formula (S P) ltac:(lia)).
  rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
Theorem cstep_f P (e : Z) H : 1 <= P -> (cstep P e H + c1 (S P) = 4 * (e + c1 P) + Z.of_nat H - 4)%Z.
Proof. intro HP. unfold cstep. rewrite (beta_c1 P HP). lia. Qed.
Fixpoint hc (q : nat) : list nat := match q with O => [6 * Lp 0] | S q' => 6 * Lp (S q') :: hc q' end.
Lemma six_Lp j : (Z.of_nat (6 * Lp j) = 2 * 4 ^ Z.of_nat (S j) - 2)%Z.
Proof. pose proof (Lp_Z j). lia. Qed.
Lemma clast_cons P (e : Z) H Hs : clast P e (H :: Hs) = clast (S P) (cstep P e H) Hs.
Proof. reflexivity. Qed.
Definition candidate (P : nat) (T : Z) (finish : list ps -> list ps) : list (nat * list ps) :=
  if (T <? 0)%Z then [] else
  let '(w, d) := lin3z09_word.digits (Z.to_N T) P in
  if (d <=? 1)%N then [(1 - N.to_nat d, finish w)] else [].
Definition cand (P : nat) (f : Z) : list (nat * list ps) :=
  let T := (f mod 4 - f)%Z in
  candidate P T (fun w => w) ++ candidate P (T + 4) (fun w => removelast w ++ [pDp]).
Fixpoint firstOK (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      if contactChk P f h w then
        match outW h w (gapOf P f h w) with Some o => Some o | None => firstOK P f cs' end
      else firstOK P f cs'
  end.
Lemma firstOK_sound P f cs o : firstOK P f cs = Some o ->
  exists h w, contactChk P f h w = true /\ outW h w (gapOf P f h w) = Some o.
Proof.
  induction cs as [|[h w] cs IH]; cbn [firstOK]; [discriminate|].
  destruct (contactChk P f h w) eqn:Ec; [|exact IH].
  destruct (outW h w (gapOf P f h w)) eqn:Eo; [|exact IH].
  intro E. inversion E; subst. exists h, w. auto.
Qed.
Fixpoint climbChk (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOK P f (cand P f) with
        | None => None
        | Some o' => climbChk (S P) (4 * f + H - 4) Hz' o'
        end
      else None
  end.
Theorem climbChk_sound Hs : forall P (e : Z) o Pt ft ot, 1 <= P ->
  climbChk P (e + c1 P) (map Z.of_nat Hs) o = Some (Pt, ft, ot) ->
  ClimbOK P e Hs /\ Pt = length Hs + P /\ ft = (clast P e Hs + c1 Pt)%Z.
Proof.
  induction Hs as [|H Hs IH]; intros P e o Pt ft ot HP HC.
  - cbn in HC. inversion HC; subst. cbn. split; [exact I|]. split; reflexivity.
  - cbn [map climbChk] in HC.
    destruct (andb (andb (Z.leb (e + c1 P) 2) (Z.even (e + c1 P))) (Z.leb 4 (Z.of_nat H))) eqn:Eb; [|discriminate].
    apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [E2 Ev].
    apply Z.leb_le in E2. apply Z.leb_le in E4.
    destruct (firstOK P (e + c1 P) (cand P (e + c1 P))) as [o'|] eqn:Ef; [|discriminate].
    destruct (firstOK_sound _ _ _ _ Ef) as (h & w & Hc & Ho).
    pose proof (canonC_chk P e h w (fst o') (snd o') Hc ltac:(rewrite Ho; destruct o'; reflexivity)) as HCC.
    replace (4 * (e + c1 P) + Z.of_nat H - 4)%Z with (cstep P e H + c1 (S P))%Z in HC
      by (rewrite (cstep_f P e H HP); reflexivity).
    destruct (IH (S P) (cstep P e H) o' Pt ft ot ltac:(lia) HC) as (HOK & HPt & Hft).
    pose proof (c1_ge P HP). pose proof (c1_mod4 P) as M.
    split; [|split; [cbn [length]; lia | rewrite clast_cons; exact Hft]].
    cbn [ClimbOK]. split; [lia|]. split.
    + apply Z.mod_divide in M; [|lia]. destruct M as [m Hm].
      apply Z.even_spec in Ev. destruct Ev as [k Hk]. apply Z.even_spec. exists (k - 2 * m)%Z. lia.
    + split; [exact HCC|]. split; [lia | exact HOK].
Qed.
Fixpoint hcZ (q : nat) : list Z := match q with O => [6%Z] | S q' => (2 * 4 ^ Z.of_nat (S (S q')) - 2)%Z :: hcZ q' end.
Lemma hcZ_eq q : map Z.of_nat (hc q) = hcZ q.
Proof.
  induction q as [|q IH]; [reflexivity|].
  change (hc (S q)) with (6 * Lp (S q) :: hc q). cbn [map hcZ]. rewrite IH, six_Lp. reflexivity.
Qed.
End lin3d32_climb.
