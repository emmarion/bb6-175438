From L3 Require Import e0_to_e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump.
Import lin3k_phi lin3b1_jump lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition offp (x : ps) (l : N) : N :=
  match x with pDp => 0 | pD => 1 | pC => l + 1 | pBp => 2 * l + 1 | pB => 2 * l + 2 | pA => 3 * l + 2 end.
Fixpoint valW (w : list ps) : N := match w with [] => 0 | x :: v => offp x (LpN (length v)) + valW v end.
Definition nfz (x : ps) : bool := match x with pDp | pBp => false | _ => true end.
Fixpoint okW (w : list ps) : Prop :=
  match w with
  | [] => True
  | x :: v => okW v /\ match x with pDp | pBp => v = [] | pA => valW v + 2 <= LpN (length v) | _ => True end
  end.
Definition tdg (x : ps) : N := match x with pD | pDp => 0 | pC => 1 | pB | pBp => 2 | pA => 3 end.
Definition dlt (x : ps) : N := match x with pD => 3 | pC => 2 | pB => 4 | pA => 3 | pDp => 0 | pBp => 1 end.
Definition ccl (x : ps) : N := match x with pA => 1 | pB => 2 | pBp => 3 | pC => 0 | pD => 1 | pDp => 2 end.
Fixpoint Tv (w : list ps) : N := match w with [] => 0 | x :: v => tdg x * 4 ^ N.of_nat (S (length v)) + Tv v end.
Fixpoint sD (w : list ps) : N := match w with [] => 0 | x :: v => dlt x + sD v end.
Fixpoint cellsW (w : list ps) : N := match w with [] => 0 | x :: v => ccl x + cellsW v end.
Fixpoint fzl (w : list ps) : bool := match w with [] => true | [_] => true | x :: v => nfz x && fzl v end.
Definition NF (w : list ps) : Prop := Forall (fun x => nfz x = true) w.
Lemma LpN_pos m : 1 <= LpN m.
Proof. induction m; cbn [LpN]; lia. Qed.
Lemma LpN_S m : LpN (S m) = 4 * LpN m + 1.
Proof. reflexivity. Qed.
Lemma blkN_length P : forall rho, length (blkN P rho) = P.
Proof.
  induction P as [|P IH]; intro rho; [reflexivity|]. cbn [blkN].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [length]; rewrite IH; reflexivity.
Qed.
Ltac ncases := repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
Theorem okW_blk w : okW w -> valW w < LpN (length w) /\ blkN (length w) (valW w) = w.
Proof.
  induction w as [|x v IH]; cbn [okW valW length]; intro H.
  - split; [cbn; lia | reflexivity].
  - destruct H as [Hv Hx]. destruct (IH Hv) as [Hlt Hb].
    set (m := length v) in *. rewrite LpN_S. pose proof (LpN_pos m).
    destruct x; cbn [offp] in *.
    + split; [lia|]. cbn [blkN]. fold m. ncases. f_equal.
      transitivity (blkN m (valW v)); [f_equal; lia | exact Hb].
    + split; [lia|]. cbn [blkN]. fold m. ncases. f_equal.
      transitivity (blkN m (valW v)); [f_equal; lia | exact Hb].
    + subst v. cbn [length valW] in *. subst m. cbn. split; [lia|reflexivity].
    + split; [lia|]. cbn [blkN]. fold m. ncases. f_equal.
      transitivity (blkN m (valW v)); [f_equal; lia | exact Hb].
    + split; [lia|]. cbn [blkN]. fold m. ncases. f_equal.
      transitivity (blkN m (valW v)); [f_equal; lia | exact Hb].
    + subst v. cbn [length valW] in *. subst m. cbn. split; [lia|reflexivity].
Qed.
Lemma fzl_cons x v : nfz x = true -> fzl (x :: v) = fzl v.
Proof. intro H. destruct v as [|y v]; [reflexivity|]. cbn [fzl]. rewrite H. reflexivity. Qed.
Theorem blk_okW P : forall rho, rho < LpN P -> fzl (blkN P rho) = true ->
  okW (blkN P rho) /\ valW (blkN P rho) = rho.
Proof.
  induction P as [|m IH]; intros rho Hr Hf.
  - cbn in Hr. cbn. split; [exact I | lia].
  - rewrite LpN_S in Hr.
    cbn [blkN] in Hf |- *.
    destruct (N.eqb_spec rho 0) as [E0|E0].
    +  destruct m as [|m].
      * cbn. subst. split; [split; [exact I | reflexivity] | reflexivity].
      * exfalso. destruct (blkN (S m) (LpN (S m) - 1)) eqn:E;
          [pose proof (blkN_length (S m) (LpN (S m) - 1)) as HL; rewrite E in HL; discriminate|].
        cbn in Hf. discriminate.
    + destruct (N.leb_spec rho (LpN m)).
      * rewrite fzl_cons in Hf by reflexivity. destruct (IH (rho - 1) ltac:(lia) Hf) as [J1 J2].
        cbn [okW valW offp]. try rewrite blkN_length; rewrite J2. split; [split; [exact J1 | exact I] | lia].
      * destruct (N.leb_spec rho (2 * LpN m)).
        -- rewrite fzl_cons in Hf by reflexivity. destruct (IH (rho - LpN m - 1) ltac:(lia) Hf) as [J1 J2].
           cbn [okW valW offp]. try rewrite blkN_length; rewrite J2. split; [split; [exact J1 | exact I] | lia].
        -- destruct (N.eqb_spec rho (2 * LpN m + 1)).
           ++ destruct m as [|m].
              ** cbn. subst. cbn. split; [split; [exact I | reflexivity] | reflexivity].
              ** exfalso. destruct (blkN (S m) (LpN (S m) - 1)) eqn:E;
                   [pose proof (blkN_length (S m) (LpN (S m) - 1)) as HL; rewrite E in HL; discriminate|].
                 cbn in Hf. discriminate.
           ++ destruct (N.leb_spec rho (3 * LpN m + 1)).
              ** rewrite fzl_cons in Hf by reflexivity. destruct (IH (rho - 2 * LpN m - 2) ltac:(lia) Hf) as [J1 J2].
                 cbn [okW valW offp]. try rewrite blkN_length; rewrite J2. split; [split; [exact J1 | exact I] | lia].
              ** rewrite fzl_cons in Hf by reflexivity. destruct (IH (rho - 3 * LpN m - 2) ltac:(lia) Hf) as [J1 J2].
                 cbn [okW valW offp]. try rewrite blkN_length; rewrite J2. split; [split; [exact J1 | lia] | lia].
Qed.
Lemma off3 x m : 3 * offp x (LpN m) = tdg x * 4 ^ N.of_nat (S m) + dlt x.
Proof. pose proof (LpN_q m). destruct x; cbn [offp tdg dlt]; lia. Qed.
Theorem T_rel w : 3 * valW w = Tv w + sD w.
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [valW Tv sD].
  pose proof (off3 x (length v)). lia.
Qed.
Lemma pow4_S n : 4 ^ N.of_nat (S n) = 4 * 4 ^ N.of_nat n.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.
Lemma tdg_le x : tdg x <= 3.
Proof. destruct x; cbn; lia. Qed.
Lemma Tv_bnd w : Tv w + 4 <= 4 ^ N.of_nat (S (length w)).
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Tv length].
  rewrite (pow4_S (S (length v))). pose proof (tdg_le x).
  nia.
Qed.
Lemma Tv_app u w : Tv (u ++ w) = 4 ^ N.of_nat (length w) * Tv u + Tv w.
Proof.
  induction u as [|x u IH]; [cbn; lia|]. cbn [app Tv]. rewrite IH, length_app.
  replace (N.of_nat (S (length u + length w))) with (N.of_nat (S (length u)) + N.of_nat (length w)) by lia.
  rewrite N.pow_add_r. ring.
Qed.
Lemma Tv_div4 w : exists k, Tv w = 4 * k.
Proof.
  induction w as [|x v [k IH]]; [exists 0; reflexivity|]. cbn [Tv]. rewrite pow4_S, IH.
  exists (tdg x * 4 ^ N.of_nat (length v) + k). ring.
Qed.
Theorem Tv_digit u x v : (Tv (u ++ x :: v) / 4 ^ N.of_nat (S (length v))) mod 4 = tdg x.
Proof.
  rewrite Tv_app. cbn [Tv length].
  set (Q := 4 ^ N.of_nat (S (length v))).
  assert (HQ : Q <> 0) by (unfold Q; apply N.pow_nonzero; lia).
  pose proof (Tv_bnd v) as Hb. fold Q in Hb.
  destruct (Tv_div4 u) as [k Hk]. rewrite Hk.
  replace (Q * (4 * k) + (tdg x * Q + Tv v)) with ((4 * k + tdg x) * Q + Tv v) by ring.
  rewrite N.div_add_l by exact HQ. rewrite (N.div_small (Tv v) Q) by lia. rewrite N.add_0_r.
  pose proof (tdg_le x).
  rewrite N.add_comm, N.mul_comm, N.Div0.mod_add. apply N.mod_small. lia.
Qed.
Lemma Tv_digit_high w i : (length w < i)%nat -> (Tv w / 4 ^ N.of_nat i) mod 4 = 0.
Proof.
  intro H. pose proof (Tv_bnd w).
  assert (4 ^ N.of_nat (S (length w)) <= 4 ^ N.of_nat i) by (apply N.pow_le_mono_r; lia).
  rewrite N.div_small by lia. reflexivity.
Qed.
Lemma split_at (w : list ps) k : (k < length w)%nat -> exists u x v, w = u ++ x :: v /\ length v = k.
Proof.
  induction w as [|y w IH]; intro H; cbn [length] in H; [lia|].
  destruct (Nat.lt_ge_cases k (length w)) as [Hk|Hk].
  - destruct (IH Hk) as (u & x & v & -> & Hv). exists (y :: u), x, v. split; [reflexivity | exact Hv].
  - exists (@nil ps), y, w. split; [reflexivity | lia].
Qed.
Lemma app_last_split (u : list ps) x v' w b : u ++ x :: v' = w ++ [b] -> v' <> [] ->
  exists v, v' = v ++ [b] /\ w = u ++ x :: v.
Proof.
  intros E Hn. destruct (exists_last Hn) as (v & y & ->).
  rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E1 E2]. subst.
  exists v. split; reflexivity.
Qed.
Lemma sD_app u v : sD (u ++ v) = sD u + sD v.
Proof. induction u as [|x u IH]; cbn [app sD]; lia. Qed.
Lemma cellsW_app u v : cellsW (u ++ v) = cellsW u + cellsW v.
Proof. induction u as [|x u IH]; cbn [app cellsW]; lia. Qed.
Lemma cellsW_nf w : NF w -> cellsW w + 2 * N.of_nat (length w) = sD w.
Proof.
  induction w as [|x w IH]; intro H; [reflexivity|]. inversion H as [|? ? Hx Hw]; subst.
  cbn [cellsW sD length]. rewrite Nat2N.inj_succ. specialize (IH Hw).
  destruct x; cbn [ccl dlt nfz] in Hx |- *; try discriminate; lia.
Qed.
Fixpoint cntB (w : list ps) : N := match w with [] => 0 | pB :: v => 1 + cntB v | _ :: v => cntB v end.
Fixpoint cntC (w : list ps) : N := match w with [] => 0 | pC :: v => 1 + cntC v | _ :: v => cntC v end.
Lemma sD_count w : NF w -> sD w + cntC w = 3 * N.of_nat (length w) + cntB w.
Proof.
  induction w as [|x w IH]; intro H; [reflexivity|]. inversion H as [|? ? Hx Hw]; subst.
  specialize (IH Hw). cbn [length]. rewrite Nat2N.inj_succ.
  destruct x; cbn [sD cntB cntC dlt nfz] in Hx |- *; try discriminate; lia.
Qed.
Lemma offp_shift x m : nfz x = true -> offp x (LpN (S m)) + dlt x = 4 * offp x (LpN m).
Proof. intro H. rewrite LpN_S. destruct x; cbn [offp dlt nfz] in H |- *; try discriminate; lia. Qed.
Lemma val_snoc w y : NF w -> valW (w ++ [y]) + sD w = 4 * valW w + offp y 1.
Proof.
  induction w as [|x w IH]; intro H.
  - cbn. lia.
  - inversion H as [|? ? Hx Hw]; subst. specialize (IH Hw). cbn [app valW sD].
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
    pose proof (offp_shift x (length w) Hx). lia.
Qed.
Theorem snoc_ok w y : okW w -> NF w -> (y = pDp \/ y = pD \/ y = pC) -> okW (w ++ [y]).
Proof.
  induction w as [|x w IH]; intros Hok Hn Hy.
  - cbn. split; [exact I|]. destruct Hy as [->|[->| ->]]; [reflexivity|exact I|exact I].
  - inversion Hn as [|? ? Hx Hw]; subst. destruct Hok as [Hok Hc].
    cbn [app okW]. split; [exact (IH Hok Hw Hy)|].
    destruct x; cbn in Hx; try discriminate; try exact I.
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r, LpN_S.
    pose proof (val_snoc w y Hw).
    assert (offp y 1 <= 2) by (destruct Hy as [->|[->| ->]]; cbn; lia). lia.
Qed.
Definition dec (x : ps) : ps := match x with pA => pC | pB => pD | y => y end.
Definition inc (x : ps) : ps := match x with pDp => pD | pD => pC | y => y end.
Lemma val_last v y y' : valW (v ++ [y']) + offp y 1 = valW (v ++ [y]) + offp y' 1.
Proof.
  induction v as [|x v IH]; [cbn; lia|]. cbn [app valW]. rewrite !length_app. cbn [length]. lia.
Qed.
Lemma val_mid u v1 v2 : length v1 = length v2 -> valW (u ++ v1) + valW v2 = valW (u ++ v2) + valW v1.
Proof.
  intro HL. induction u as [|x u IH]; [cbn; lia|]. cbn [app valW]. rewrite !length_app, HL. lia.
Qed.
Lemma NF_app u v : NF (u ++ v) <-> NF u /\ NF v.
Proof. unfold NF. apply Forall_app. Qed.
Lemma sD_suffix u v : sD v <= sD (u ++ v).
Proof. rewrite sD_app. lia. Qed.
Lemma tdg_nA x : x <> pA -> tdg x <= 2.
Proof. destruct x; cbn; try lia. congruence. Qed.
Theorem okW_crit2 u v : NF u -> okW v ->
  Tv v + sD (u ++ v) + 7 <= 4 ^ N.of_nat (S (length v)) -> okW (u ++ v).
Proof.
  intros Hn Hok.
  induction u as [|y u IH]; intro Hs; [exact Hok|].
  inversion Hn as [|? ? Hy Hn']; subst.
  cbn [app okW]. split.
  - apply IH; [exact Hn'|]. pose proof (sD_suffix [y] (u ++ v)). cbn [app] in *. lia.
  - destruct y; try exact I; cbn in Hy; try discriminate.
    pose proof (T_rel (u ++ v)) as ET.
    rewrite Tv_app in ET.
    rewrite pow4_S in Hs.
    set (A := 4 ^ N.of_nat (length v)) in *.
    set (B := 4 ^ N.of_nat (S (length u))).
    pose proof (Tv_bnd u) as Hu. fold B in Hu.
    pose proof (sD_suffix [pA] (u ++ v)) as Hs2. cbn [app sD dlt] in Hs, Hs2.
    pose proof (LpN_q (length (u ++ v))) as HL.
    rewrite length_app in HL.
    replace (N.of_nat (S (length u + length v))) with (N.of_nat (S (length u)) + N.of_nat (length v)) in HL by lia.
    rewrite N.pow_add_r in HL. fold A B in HL.
    rewrite length_app.
    assert (A * Tv u + 4 * A <= B * A) by nia.
    lia.
Qed.
Theorem okW_crit u z r : NF u -> okW (z :: r) -> z <> pA ->
  sD (u ++ z :: r) + 7 <= 4 ^ N.of_nat (S (length r)) -> okW (u ++ z :: r).
Proof.
  intros Hu Hok Hz Hs. apply okW_crit2; [exact Hu|exact Hok|]. cbn [Tv length]. pose proof (Tv_bnd r) as Hr. pose proof (tdg_nA z Hz) as Ht.
  rewrite (pow4_S (S (length r))). set (A := 4 ^ N.of_nat (S (length r))) in *. assert (tdg z * A <= 2 * A) by nia. lia.
Qed.
Definition pairOf (t : N) : ps := if t =? 0 then pD else if t =? 1 then pC else if t =? 2 then pB else pA.
Lemma pairOf_tdg x : nfz x = true -> pairOf (tdg x) = x.
Proof. destruct x; cbn; congruence. Qed.
Fixpoint lowW (T : N) (h : nat) : list ps :=
  match h with O => [] | S h' => pairOf ((T / 4 ^ N.of_nat (S h')) mod 4) :: lowW T h' end.
Theorem lowW_eq h : forall u v, NF v -> length v = h -> lowW (Tv (u ++ v)) h = v.
Proof.
  induction h as [|h IH]; intros u v Hn Hl.
  - destruct v; [reflexivity|discriminate].
  - destruct v as [|z v]; [discriminate|]. cbn [length] in Hl. injection Hl as Hl.
    inversion Hn as [|? ? Hz Hv]; subst. cbn [lowW].
    rewrite Tv_digit, pairOf_tdg by exact Hz. f_equal.
    replace (u ++ z :: v) with ((u ++ [z]) ++ v) by (rewrite <- app_assoc; reflexivity).
    apply IH; [exact Hv | reflexivity].
Qed.
Fixpoint okb (w : list ps) : bool :=
  match w with
  | [] => true
  | x :: v => okb v && match x with
                       | pDp | pBp => match v with [] => true | _ => false end
                       | pA => valW v + 2 <=? LpN (length v)
                       | _ => true
                       end
  end.
Lemma okb_ok w : okb w = true -> okW w.
Proof.
  induction w as [|x v IH]; intro H; [exact I|]. cbn [okb] in H. apply andb_prop in H as [H1 H2].
  split; [exact (IH H1)|]. destruct x; try exact I; try (destruct v; [reflexivity|discriminate]).
  apply N.leb_le. exact H2.
Qed.
Fixpoint nfb (w : list ps) : bool := match w with [] => true | x :: v => nfz x && nfb v end.
Lemma nfb_NF w : nfb w = true -> NF w.
Proof.
  induction w as [|x v IH]; intro H; [constructor|]. cbn [nfb] in H. apply andb_prop in H as [H1 H2].
  constructor; [exact H1 | exact (IH H2)].
Qed.
Lemma fzl_nfb w b : nfb w = true -> fzl (w ++ [b]) = true.
Proof.
  induction w as [|x v IH]; intro H; [reflexivity|]. cbn [nfb] in H. apply andb_prop in H as [H1 H2].
  cbn [app]. rewrite fzl_cons by exact H1. exact (IH H2).
Qed.
Definition incc (x : ps) : ps := match x with pD => pB | pC => pA | y => y end.
Lemma val_rep c Y Z : length Y = length Z ->
  valW (repeat pA c ++ Z) + LpN (length Z) + valW Y = valW (repeat pD c ++ Y) + LpN (c + length Z) + valW Z.
Proof.
  intro HL. induction c as [|c IH]; [cbn; lia|].
  cbn [repeat app valW]. rewrite !length_app, repeat_length, HL. cbn [offp].
  replace (S c + length Z)%nat with (S (c + length Z)) by lia. rewrite LpN_S. lia.
Qed.
Lemma sD_rep y c : sD (repeat y c) = N.of_nat c * dlt y.
Proof. induction c as [|c IH]; [reflexivity|]. cbn [repeat sD]. rewrite IH. lia. Qed.
Lemma cellsW_rep y c : cellsW (repeat y c) = N.of_nat c * ccl y.
Proof. induction c as [|c IH]; [reflexivity|]. cbn [repeat cellsW]. rewrite IH. lia. Qed.
Lemma lowW_S T h : lowW T (S h) = pairOf ((T / 4 ^ N.of_nat (S h)) mod 4) :: lowW T h.
Proof. reflexivity. Qed.
Lemma lowW_length T h : length (lowW T h) = h.
Proof. induction h as [|h IH]; cbn [lowW length]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma lowW_zeros T p c : (forall k, (k < c)%nat -> (T / 4 ^ N.of_nat (S (k + p))) mod 4 = 0) ->
  lowW T (c + p) = repeat pD c ++ lowW T p.
Proof.
  induction c as [|c IH]; intro H0; [reflexivity|].
  cbn [Nat.add lowW repeat app]. rewrite (H0 c) by lia. f_equal. apply IH. intros k Hk. apply H0. lia.
Qed.
Lemma Tv_last0 w b : tdg b = 0 -> Tv (w ++ [b]) = Tv (w ++ [pD]).
Proof. intro H. rewrite !Tv_app. cbn [Tv length]. rewrite H. reflexivity. Qed.
Lemma lowW_split w b h : NF w -> tdg b = 0 -> (h <= S (length w))%nat ->
  exists u, w ++ [pD] = u ++ lowW (Tv (w ++ [b])) h.
Proof.
  intros Hn Hb Hh. rewrite Tv_last0 by exact Hb.
  set (W := w ++ [pD]).
  assert (HW : NF W) by (apply NF_app; split; [exact Hn | constructor; [reflexivity | constructor]]).
  assert (HL : length W = S (length w)) by (unfold W; rewrite length_app; cbn; lia).
  exists (firstn (length W - h) W).
  assert (Ev : lowW (Tv (firstn (length W - h) W ++ skipn (length W - h) W)) h = skipn (length W - h) W).
  { apply lowW_eq.
    - unfold NF in *. rewrite <- (firstn_skipn (length W - h) W) in HW. apply Forall_app in HW. apply HW.
    - rewrite length_skipn. lia. }
  rewrite firstn_skipn in Ev. rewrite Ev. symmetry. apply firstn_skipn.
Qed.
