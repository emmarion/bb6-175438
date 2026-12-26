From L3 Require lin3c3_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late lin3d18_even lin3d20_eA lin3d28_climb.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Fixpoint rhoT (w : list ps) : option (Z * Z) :=
  match w with
  | [] => Some (0%Z, 1%Z)
  | x :: w' =>
      match rhoT w' with
      | None => None
      | Some (r, l) =>
          let l' := (4 * l + 1)%Z in
          match x with
          | pD => Some ((1 + r)%Z, l')
          | pC => Some ((l + 1 + r)%Z, l')
          | pB => Some ((2 * l + 2 + r)%Z, l')
          | pA => if (r + 2 <=? l)%Z then Some ((3 * l + 2 + r)%Z, l') else None
          | pDp => if (r =? l - 1)%Z then Some (0%Z, l') else None
          | pBp => if (r =? l - 1)%Z then Some ((2 * l + 1)%Z, l') else None
          end
      end
  end.
Lemma rhoT_cons x w : rhoT (x :: w) =
  match rhoT w with
  | None => None
  | Some (r, l) =>
      let l' := (4 * l + 1)%Z in
      match x with
      | pD => Some ((1 + r)%Z, l')
      | pC => Some ((l + 1 + r)%Z, l')
      | pB => Some ((2 * l + 2 + r)%Z, l')
      | pA => if (r + 2 <=? l)%Z then Some ((3 * l + 2 + r)%Z, l') else None
      | pDp => if (r =? l - 1)%Z then Some (0%Z, l') else None
      | pBp => if (r =? l - 1)%Z then Some ((2 * l + 1)%Z, l') else None
      end
  end.
Proof. reflexivity. Qed.
Ltac getrl H r l :=
  cbv zeta in H;
  let E1 := fresh in let E2 := fresh in
  pose proof (f_equal (fun o => match o with Some p => fst p | None => 0%Z end) H) as E1;
  pose proof (f_equal (fun o => match o with Some p => snd p | None => 0%Z end) H) as E2;
  cbv beta iota delta [fst snd] in E1, E2; clear H; subst r l.
Theorem rhoT_spec : forall w r l, rhoT w = Some (r, l) ->
  l = Z.of_nat (Lp (length w)) /\ (0 <= r < l)%Z /\ blk (length w) (Z.to_nat r) = w.
Proof.
  induction w as [|x w IH]; intros r l H.
  - cbn in H. getrl H r l. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - rewrite rhoT_cons in H. destruct (rhoT w) as [[r' l']|] eqn:Hw; [|discriminate].
    destruct (IH r' l' eq_refl) as (Hl & Hr & Hb).
    change (length (x :: w)) with (S (length w)). change (Lp (S (length w))) with (4 * Lp (length w) + 1).
    pose proof (Lp_pos (length w)) as Hp.
    destruct x.
    + destruct (Z.leb_spec (r' + 2) l') as [Ha|Ha]; [|discriminate]. getrl H r l.
      split; [lia|]. split; [lia|].
      rewrite blkS_A by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + getrl H r l. split; [lia|]. split; [lia|].
      rewrite blkS_B by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + destruct (Z.eqb_spec r' (l' - 1)) as [Ha|Ha]; [|discriminate]. getrl H r l.
      split; [lia|]. split; [lia|].
      rewrite blkS_b by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + getrl H r l. split; [lia|]. split; [lia|].
      rewrite blkS_C by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + getrl H r l. split; [lia|]. split; [lia|].
      rewrite blkS_D by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + destruct (Z.eqb_spec r' (l' - 1)) as [Ha|Ha]; [|discriminate]. getrl H r l.
      split; [lia|]. split; [lia|].
      replace (Z.to_nat 0) with 0 by reflexivity. rewrite blkS_0. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
Qed.
Definition sOf (P h : nat) (r : Z) : nat := if h =? 1 then Z.to_nat r + 1 else Z.to_nat r + Lp P + 1.
Lemma phiO_sOf P h w r l : rhoT w = Some (r, l) -> length w = P -> h <= 1 ->
  1 <= sOf P h r <= 2 * Lp P /\ phiO P (sOf P h r) = 2 :: h :: dg w ++ [0].
Proof.
  intros H HL Hh. destruct (rhoT_spec w r l H) as (Hl & Hr & Hb). rewrite HL in Hl, Hb.
  unfold sOf, phiO. destruct (Nat.eqb_spec h 1) as [->|Hh1].
  - split; [lia|]. replace (Z.to_nat r + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Z.to_nat r + 1 <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
    replace (Z.to_nat r + 1 - 1) with (Z.to_nat r) by lia. rewrite Hb. reflexivity.
  - assert (h = 0) by lia. subst h. split; [lia|].
    replace (Z.to_nat r + Lp P + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Z.to_nat r + Lp P + 1 <=? Lp P) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (Z.to_nat r + Lp P + 1 - Lp P - 1) with (Z.to_nat r) by lia. rewrite Hb. reflexivity.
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
  intro Hb. pose proof (rndc_carry w Hb) as Hc. unfold rnd.
  destruct (rndc false w) as [[w1 c1'] e1]. destruct (rndc true w) as [[w2 c2] e2]. destruct Hc as [He _].
  exact He.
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
  { pose proof (rhoT_spec w2 r2 l2 Hw2) as (_ & _ & Hb2).
    assert (Hlen : length (fst (fst (rnd (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])))) =
                   length (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])).
    { clear. generalize (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp]). intro v. unfold rnd.
      generalize true. induction v as [|x v IH]; intro cin; [reflexivity|].
      destruct x; cbn [rndc]; try (destruct (rndc cin v) as [[? ?] ?] eqn:E; cbn [fst length];
        specialize (IH cin); rewrite E in IH; cbn [fst] in IH; rewrite IH; reflexivity).
      reflexivity. }
    rewrite Er in Hlen. cbn [fst] in Hlen. rewrite Hlen, length_app, HL. cbn. lia. }
  destruct (phiO_sOf (S P) (if c then S h else h) w2 r2 l2 Hw2 HL2 Hh2) as (Hs2 & HX2).
  exists (sOf (S P) (if c then S h else h) r2). split; [lia|].
  rewrite HX2, addLast_2h. reflexivity.
Qed.
