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
Lemma dg_le1 w : NF w -> Forall (fun d => (d <= 1)%nat) (dg w).
Proof.
  induction 1 as [|x w Hx Hw IH]; [constructor|]. cbn [dg]. apply Forall_app. split; [|exact IH].
  destruct x; cbn in Hx; try discriminate; repeat constructor; lia.
Qed.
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
Lemma fzl_cons x v : nfz x = true -> fzl (x :: v) = fzl v.
Proof. intro H. destruct v as [|y v]; [reflexivity|]. cbn [fzl]. rewrite H. reflexivity. Qed.

(* In a decoded word a marked digit points to the last index of its
   suffix. It contributes that index to valW, so subtract it once. *)
Fixpoint fex (w : list ps) : N :=
  match w with [] => 0 | x :: v => (if nfz x then 0 else LpN (length v) - 1) + fex v end.
Definition idx (w : list ps) : N := valW w - fex w.
Fixpoint okG (w : list ps) : Prop :=
  match w with
  | [] => True
  | x :: v => okG v /\ match x with
                       | pDp | pBp => idx v + 1 = LpN (length v)
                       | pA => idx v + 2 <= LpN (length v)
                       | _ => True
                       end
  end.

Lemma decode_block P : forall rho, rho < LpN P ->
  okG (blkN P rho) /\ valW (blkN P rho) = rho + fex (blkN P rho).
Proof.
  induction P as [|m IH]; intros rho Hr; [cbn in *; split; [exact I|lia]|].
  rewrite LpN_S in Hr. pose proof (LpN_pos m).
  rewrite blkN_x. cbv zeta. ncases.
  all: match goal with |- okG (_ :: blkN _ ?r) /\ _ =>
    destruct (IH r ltac:(lia)) as [G V] end.
  all: cbn [okG valW fex offp nfz]; unfold idx; rewrite ?blkN_length;
    split; [split; [exact G|first [exact I|lia]]|lia].
Qed.
Corollary blk_okG P rho : rho < LpN P -> okG (blkN P rho).
Proof. intro H. exact (proj1 (decode_block P rho H)). Qed.
Corollary valW_blkN P rho : rho < LpN P -> valW (blkN P rho) = rho + fex (blkN P rho).
Proof. intro H. exact (proj2 (decode_block P rho H)). Qed.
Corollary idx_blkN P rho : rho < LpN P -> idx (blkN P rho) = rho.
Proof. intro H. unfold idx. rewrite (valW_blkN P rho H). lia. Qed.
Theorem okG_blk w : okG w -> fex w <= valW w /\ idx w < LpN (length w) /\ blkN (length w) (idx w) = w.
Proof.
  induction w as [|x v IH]; cbn [okG]; intro H.
  - cbn. split; [lia|]. split; [lia|reflexivity].
  - destruct H as [Hv Hx]. destruct (IH Hv) as (Hf & Hlt & Hb).
    set (m := length v) in *.
    assert (Ei : idx (x :: v) = offp x (LpN m) + idx v - (if nfz x then 0 else LpN m - 1)).
    { unfold idx in *. cbn [valW fex]. fold m. lia. }
    assert (Ef : fex (x :: v) <= valW (x :: v)).
    { cbn [valW fex]. fold m. unfold idx in *. destruct x; cbn [nfz offp]; lia. }
    split; [exact Ef|]. cbn [length]. fold m. rewrite LpN_S.
    pose proof (lin3e0_fastphi.blkN_x m (idx (x :: v))) as E. cbv zeta in E. rewrite E. clear E.
    rewrite Ei. clear Ei Ef.
    destruct x; cbn [offp nfz] in *; split; try lia.
    all: ncases; f_equal; transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
Qed.

(* Ordinary words allow a mark only in the final position. *)
Lemma fex_okW w : okW w -> fex w = 0.
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [okW fex]. intros [Hv Hx]. rewrite (IH Hv).
  destruct x; cbn [nfz]; try reflexivity; subst v; reflexivity.
Qed.
Lemma idx_okW w : okW w -> idx w = valW w.
Proof. intro H. unfold idx. rewrite (fex_okW w H). lia. Qed.
Theorem okW_okG w : okW w -> okG w.
Proof.
  induction w as [|x v IH]; [exact (fun _ => I)|]. cbn [okW okG]. intros [Hv Hx]. split; [exact (IH Hv)|].
  rewrite (idx_okW v Hv). destruct x; try exact I; try exact Hx; subst v; reflexivity.
Qed.
Lemma okW_fzl w : okW w -> fzl w = true.
Proof.
  induction w as [|x v IH]; [reflexivity|]. intros [H D].
  destruct x; try (rewrite fzl_cons by reflexivity; exact (IH H)); subst v; reflexivity.
Qed.
Lemma okG_fzl w : okG w -> fzl w = true -> okW w.
Proof.
  induction w as [|x v IH]; [intros; exact I|]. intros [G D] H.
  assert (Hv : fzl v = true) by (destruct v; [reflexivity|apply andb_prop in H; tauto]).
  specialize (IH G Hv). split; [exact IH|]. rewrite (idx_okW v IH) in D.
  destruct x; try exact I; try exact D; destruct v; try reflexivity; discriminate.
Qed.
Theorem okW_blk w : okW w -> valW w < LpN (length w) /\ blkN (length w) (valW w) = w.
Proof.
  intro H. destruct (okG_blk w (okW_okG w H)) as (_ & B & E).
  rewrite (idx_okW w H) in B, E. exact (conj B E).
Qed.
Theorem blk_okW P : forall rho, rho < LpN P -> fzl (blkN P rho) = true ->
  okW (blkN P rho) /\ valW (blkN P rho) = rho.
Proof.
  intros rho H F. pose proof (okG_fzl _ (blk_okG P rho H) F) as W.
  split; [exact W|]. rewrite <- (idx_okW _ W). exact (idx_blkN P rho H).
Qed.

(* The checker returns the scale and the slack below its last index.
   A leading mark requires zero slack. Ordinary words use the very
   same test with the extra restriction on the position of the mark. *)
Lemma Some_pair (a b c d : N) : Some (a, b) = Some (c, d) -> c = a /\ d = b.
Proof. intro H. injection H as E1 E2. split; symmetry; assumption. Qed.
Definition okG1 (x : ps) (r : option (N * N)) : option (N * N) :=
  match r with
  | None => None
  | Some (l, sl) =>
    match x with
    | pDp => if sl =? 0 then Some (4 * l + 1, 4 * l) else None
    | pBp => if sl =? 0 then Some (4 * l + 1, 2 * l - 1) else None
    | lin3k_phi.pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
    | pD => Some (4 * l + 1, sl + 3 * l)
    | pC => Some (4 * l + 1, sl + 2 * l)
    | pB => Some (4 * l + 1, sl + l - 1)
    end
  end.
Fixpoint okGS (w : list ps) : option (N * N) := match w with [] => Some (1, 0) | x :: v => okG1 x (okGS v) end.
Lemma okGS_ok w : forall l sl, okGS w = Some (l, sl) ->
  okG w /\ fex w <= valW w /\ l = LpN (length w) /\ idx w + sl + 1 = l.
Proof.
  induction w as [|x v IH]; intros l sl H.
  - cbn in H. injection H as <- <-. cbn. repeat split; lia.
  - cbn [okGS] in H. destruct (okGS v) as [[l0 s0]|]; [|discriminate].
    destruct (IH l0 s0 eq_refl) as (Hv & Hf & El & Es). clear IH.
    pose proof (LpN_pos (length v)) as Hp. rewrite <- El in Hp.
    assert (EL : LpN (length (x :: v)) = 4 * l0 + 1) by (cbn [length]; rewrite LpN_S, <- El; reflexivity).
    rewrite EL. unfold idx in *.
    destruct x; cbn [okG1] in H.
    all: try match type of H with
      | context [1 <=? ?s] => destruct (N.leb_spec 1 s); [|discriminate]
      | context [?s =? 0] => destruct (N.eqb_spec s 0); [|discriminate]
      end.
    all: apply Some_pair in H as [-> ->].
    all: cbn [okG fex valW nfz offp]; try rewrite <- El; unfold idx;
      repeat split; try assumption; lia.
Qed.
Lemma okGS_complete w : okG w -> exists l sl, okGS w = Some (l, sl).
Proof.
  induction w as [|x v IH]; intro H; [exists 1%N, 0%N; reflexivity|].
  cbn [okG] in H. destruct H as [Hv Hx]. destruct (IH Hv) as (l0 & s0 & E).
  destruct (okGS_ok v l0 s0 E) as (_ & _ & El & Es). cbn [okGS]. rewrite E. unfold okG1.
  destruct x; try eauto.
  - destruct (N.leb_spec 1 s0); [eauto|lia].
  - destruct (N.eqb_spec s0 0); [eauto|lia].
  - destruct (N.eqb_spec s0 0); [eauto|lia].
Qed.
(* Only A can reduce the slack of an ordinary prefix. Its count is
   bounded by both the prefix length and one third of its digit cost. *)
Fixpoint countA (w : list ps) : N :=
  match w with [] => 0 | pA :: v => 1 + countA v | _ :: v => countA v end.
Lemma countA_bounds u : countA u <= N.of_nat (length u) /\ 3 * countA u <= sD u.
Proof. induction u as [|x u IH]; [split; reflexivity|]. destruct x; cbn [length countA sD dlt]; lia. Qed.
Lemma okGS_ext u : NF u -> forall v l sl, okGS v = Some (l, sl) -> countA u <= sl ->
  exists l' sl', okGS (u ++ v) = Some (l', sl') /\ sl <= sl' + countA u.
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v l sl Hv H.
  - exists l, sl. split; [exact Hv|]. cbn. lia.
  - destruct (IH v l sl Hv ltac:(destruct x; cbn [countA] in H; lia)) as (m & s & E & S).
    cbn [app okGS]. rewrite E. destruct x; try discriminate; cbn [okG1 countA] in *.
    + destruct (N.leb_spec 1 s); [|lia]. eexists _, _. split; [reflexivity|lia].
    + pose proof (okGS_ok _ _ _ E) as (_ & _ & _ & L). eexists _, _. split; [reflexivity|lia].
    + eexists _, _. split; [reflexivity|lia].
    + eexists _, _. split; [reflexivity|lia].
Qed.
Lemma okGS_ext_okG u v l sl : NF u -> okGS v = Some (l, sl) -> N.of_nat (length u) <= sl -> okG (u ++ v).
Proof.
  intros Hu Hv Hl. pose proof (countA_bounds u).
  destruct (okGS_ext u Hu v l sl Hv ltac:(lia)) as (l' & sl' & E & _). exact (proj1 (okGS_ok _ _ _ E)).
Qed.

Lemma fzl_app_NF u v : NF u -> fzl (u ++ v) = fzl v.
Proof. induction 1; [reflexivity|]. cbn [app]. rewrite fzl_cons by assumption. assumption. Qed.

Lemma okGS_len w l s : okGS w = Some (l, s) -> l = LpN (length w).
Proof. intro H. exact (proj1 (proj2 (proj2 (okGS_ok w l s H)))). Qed.
Lemma okGS_A v l s : okGS v = Some (l, s) -> 1 <= s -> okGS (pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okGS]. rewrite H. cbn [okG1]. now rewrite (proj2 (N.leb_le _ _) Hs). Qed.
Lemma okGS_D v l s : okGS v = Some (l, s) -> okGS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Lemma fzl_NF w : NF w -> fzl w = true.
Proof. intro F. rewrite <- (app_nil_r w). exact (fzl_app_NF w [] F). Qed.
Lemma okGS_plain w l s : NF w -> okGS w = Some (l, s) -> okW w.
Proof. intros F H. exact (okG_fzl w (proj1 (okGS_ok _ _ _ H)) (fzl_NF _ F)). Qed.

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
(* A run contributes its digit times the difference of its two place
   values, divided by three.  Keep the equation free of subtraction. *)
Lemma Tv_rep x k t :
  3 * Tv (repeat x k ++ t) + tdg x * 4 ^ N.of_nat (S (length t)) =
  tdg x * 4 ^ N.of_nat (S (k + length t)) + 3 * Tv t.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|].
  cbn [repeat app Tv Nat.add]. rewrite length_app, repeat_length.
  rewrite (pow4_S (S (k + length t))). lia.
Qed.
Lemma Tv_runA k t :
  Tv (repeat pA k ++ t) + 4 ^ N.of_nat (S (length t)) =
  4 ^ N.of_nat (S (k + length t)) + Tv t.
Proof. pose proof (Tv_rep pA k t) as H. cbn [tdg] in H. lia. Qed.
Lemma Tv_runD k t : Tv (repeat pD k ++ t) = Tv t.
Proof. induction k; [reflexivity|assumption]. Qed.
Lemma NF_rep x k : nfz x = true -> NF (repeat x k).
Proof. intro H. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. now subst. Qed.
Lemma NF_repA k : NF (repeat pA k).
Proof. apply NF_rep. reflexivity. Qed.
Lemma Tv_div4 w : exists k, Tv w = 4 * k.
Proof.
  induction w as [|x v [k IH]]; [exists 0; reflexivity|]. cbn [Tv]. rewrite pow4_S, IH.
  exists (tdg x * 4 ^ N.of_nat (length v) + k). ring.
Qed.
Lemma Tv_mod4 w : Tv w mod 4 = 0.
Proof. destruct (Tv_div4 w) as [k ->]. rewrite N.mul_comm. apply N.Div0.mod_mul. Qed.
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
  intros F O B. rewrite sD_app in B.
  destruct (okGS_complete _ (okW_okG _ O)) as (l & s & E).
  destruct (okGS_ok _ _ _ E) as (_ & _ & L & S). rewrite (idx_okW _ O) in S.
  pose proof (T_rel v). pose proof (LpN_q (length v)). pose proof (countA_bounds u).
  destruct (okGS_ext u F v l s E ltac:(lia)) as (m & t & M & _).
  apply okG_fzl; [exact (proj1 (okGS_ok _ _ _ M))|].
  rewrite fzl_app_NF by exact F. exact (okW_fzl _ O).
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

Lemma okW_okb w : okW w -> okb w = true.
Proof.
  induction w as [|x v IH]; intro H; [reflexivity|]. destruct H as [H1 H2]. cbn [okb]. rewrite (IH H1).
  destruct x; try reflexivity; try (subst v; reflexivity). apply N.leb_le. exact H2.
Qed.

(* In a run accepted by gdb, every A consumes one unit already
   contributed by its neighbours on the right. Thus prepending the
   run preserves the slack of any suffix, including a marked one. *)
Definition fundsA (v : list ps) :=
  match v with pD :: _ | pC :: _ | pB :: _ :: _ => true | _ => false end.
Fixpoint gdb (w : list ps) : bool :=
  match w with
  | [] => true
  | x :: v => gdb v && match x with
                       | pD | pC | pB => true
                       | pA => fundsA v
                       | _ => false
                       end
  end.
Lemma gdb_prefix u t l s : gdb u = true -> okGS t = Some (l, s) ->
  exists m r, okGS (u ++ t) = Some (m, r) /\ s + (if fundsA u then 1 else 0) <= r.
Proof.
  intros G E. induction u as [|x u IH].
  - exists l, s. split; [exact E|]. cbn [fundsA]. lia.
  - apply andb_prop in G as [U X]. destruct (IH U) as (m & r & F & R).
    pose proof (okGS_len _ _ _ F) as L. pose proof (LpN_pos (length (u ++ t))).
    assert (B : s <= r) by (destruct (fundsA u); lia).
    cbn [app okGS]. rewrite F. destruct x; try discriminate; cbn [okG1 fundsA].
    + rewrite X in R. rewrite (proj2 (N.leb_le 1 r) ltac:(lia)). eexists _, _. split; [reflexivity|lia].
    + eexists _, _. split; [reflexivity|]. destruct u; [lia|]. cbn [app length] in L. rewrite LpN_S in L. pose proof (LpN_pos (length (u ++ t))). lia.
    + eexists _, _. split; [reflexivity|lia].
    + eexists _, _. split; [reflexivity|lia].
Qed.
Lemma gdb_ok w : gdb w = true -> NF w /\ okW w /\ okb w = true.
Proof.
  intro G. assert (F : NF w).
  { induction w as [|x w IH]; [constructor|]. apply andb_prop in G as [H X].
    constructor; [destruct x; try discriminate; reflexivity|exact (IH H)]. }
  destruct (gdb_prefix w [] 1 0 G eq_refl) as (m & s & E & _). rewrite app_nil_r in E.
  pose proof (okGS_plain _ _ _ F E) as W. exact (conj F (conj W (okW_okb _ W))).
Qed.
Lemma gdb_cons x v : (x = pD \/ x = pC \/ x = pB) -> gdb v = true -> gdb (x :: v) = true.
Proof. intros [->|[->| ->]] H; cbn [gdb]; rewrite H; reflexivity. Qed.
Lemma gdb_repeat x n v : (x = pD \/ x = pC \/ x = pB) -> gdb v = true -> gdb (repeat x n ++ v) = true.
Proof. intros X G. induction n as [|n IH]; [exact G|apply gdb_cons; assumption]. Qed.

(* A suffix can be replaced if both its scale and its slack increase.
   Each unmarked digit acts monotonically on that pair. A failed
   suffix gives no obligation, since no prefix can repair it. *)
Definition slack_le (o p : option (N * N)) :=
  match o,p with
  | None,_ => True
  | Some (l,s),Some (m,t) => l <= m /\ s <= t
  | _,_ => False
  end.
Lemma slack_digit x o p : nfz x = true -> slack_le o p ->
  slack_le (okG1 x o) (okG1 x p).
Proof.
  intros X H. destruct o as [[l s]|], p as [[m t]|]; try exact I; try contradiction.
  destruct H. destruct x; try discriminate; cbn [okG1 slack_le]; try (split; lia).
  destruct (N.leb_spec 1 s), (N.leb_spec 1 t); cbn [slack_le]; auto; lia.
Qed.
Lemma slack_prefix u v w : NF u -> slack_le (okGS v) (okGS w) ->
  slack_le (okGS (u ++ v)) (okGS (u ++ w)).
Proof.
  intros F M. induction F as [|x u X U IH]; [exact M|].
  exact (slack_digit x _ _ X IH).
Qed.
Lemma okG_swap u v w : NF u -> okG (u ++ v) ->
  slack_le (okGS v) (okGS w) -> okG (u ++ w).
Proof.
  intros F O M. destruct (okGS_complete _ O) as (l & s & E).
  pose proof (slack_prefix _ _ _ F M) as H. rewrite E in H.
  destruct (okGS (u ++ w)) as [[m t]|] eqn:B; [exact (proj1 (okGS_ok _ _ _ B))|contradiction].
Qed.
Lemma okW_swap u v w : NF u -> okW (u ++ v) ->
  slack_le (okGS v) (okGS w) -> fzl w = true -> okW (u ++ w).
Proof.
  intros F O M W. apply okG_fzl; [exact (okG_swap _ _ _ F (okW_okG _ O) M)|].
  rewrite fzl_app_NF by exact F. exact W.
Qed.
Theorem snoc_ok w y : okW w -> NF w -> (y = pDp \/ y = pD \/ y = pC) -> okW (w ++ [y]).
Proof.
  intros O F Y. apply (okW_swap w [] _ F); [rewrite app_nil_r; exact O| |reflexivity].
  destruct Y as [->|[->| ->]]; split; try reflexivity; discriminate.
Qed.
Lemma fex_app u v : NF u -> fex (u ++ v) = fex v.
Proof. induction 1 as [|x u Hx _ IH]; [reflexivity|]. cbn [app fex]. rewrite Hx, IH. lia. Qed.
Lemma valW_app_ge u v : valW v <= valW (u ++ v).
Proof. induction u as [|x u IH]; [cbn; lia|]. cbn [app valW]. lia. Qed.
