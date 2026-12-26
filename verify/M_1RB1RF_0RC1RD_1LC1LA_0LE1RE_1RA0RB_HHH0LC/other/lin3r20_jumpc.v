From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3r20_round.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma tdg_pairOf d : d < 4 -> tdg (pairOf d) = d.
Proof. intro H. unfold pairOf. destruct (N.eqb_spec d 0); [subst; reflexivity|].
  destruct (N.eqb_spec d 1); [subst; reflexivity|]. destruct (N.eqb_spec d 2); [subst; reflexivity|].
  cbn. lia. Qed.
Lemma lowW_length T h : length (lowW T h) = h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowW length]. rewrite IH. reflexivity. Qed.
Lemma pow4_pos h : 4 ^ h <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Theorem Tv_lowW T h : Tv (lowW T h) + T mod 4 = T mod 4 ^ N.of_nat (S h).
Proof.
  induction h as [|h IH].
  - cbn [lowW Tv]. rewrite N.add_0_l. cbn. reflexivity.
  - cbn [lowW Tv]. rewrite lowW_length.
    rewrite tdg_pairOf by (apply N.mod_lt; lia).
    rewrite <- N.add_assoc, IH.
    rewrite (pow4_S (S h)).
    rewrite (N.mul_comm 4 (4 ^ N.of_nat (S h))), N.Div0.mod_mul_r. lia.
Qed.
Lemma NF_lowW T h : NF (lowW T h).
Proof.
  induction h as [|h IH]; [constructor|]. cbn [lowW]. constructor; [|exact IH].
  unfold pairOf. repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; reflexivity.
Qed.
Lemma mod_mul_div a b c : b <> 0 -> c <> 0 -> (a mod (b * c)) / b mod c = (a / b) mod c.
Proof.
  intros Hb Hc. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm b), N.div_add by exact Hb.
  rewrite N.div_small by (apply N.mod_lt; exact Hb). rewrite N.add_0_l, N.Div0.mod_mod. reflexivity.
Qed.
Lemma mod_mul_mod a b c : b <> 0 -> c <> 0 -> (a mod (b * c)) mod b = a mod b.
Proof.
  intros Hb Hc. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm b), N.Div0.mod_add, N.Div0.mod_mod. reflexivity.
Qed.
Lemma lowW_mod T h : lowW T h = lowW (T mod 4 ^ N.of_nat (S h)) h.
Proof.
  revert T. induction h as [|h IH]; intro T; [reflexivity|]. cbn [lowW]. f_equal.
  - f_equal. rewrite (pow4_S (S h)), (N.mul_comm 4 (4 ^ N.of_nat (S h))).
    rewrite mod_mul_div by (try apply pow4_pos; lia). reflexivity.
  - rewrite (IH (T mod 4 ^ N.of_nat (S (S h)))), (IH T). f_equal.
    rewrite (pow4_S (S h)), (N.mul_comm 4 (4 ^ N.of_nat (S h))).
    rewrite mod_mul_mod by (try apply pow4_pos; lia). reflexivity.
Qed.
Theorem window_res h (T1 T2 G1 G2 c1 c2 : Z) :
  (T1 mod 4 ^ Z.of_nat (S h) = T2 mod 4 ^ Z.of_nat (S h))%Z ->
  (G1 mod 4 ^ Z.of_nat (S h) = G2 mod 4 ^ Z.of_nat (S h))%Z ->
  (c1 mod 4 ^ Z.of_nat (S h) = c2 mod 4 ^ Z.of_nat (S h))%Z ->
  ((T1 - 4 * (G1 / 4) + c1) mod 4 ^ Z.of_nat (S h) = (T2 - 4 * (G2 / 4) + c2) mod 4 ^ Z.of_nat (S h))%Z.
Proof.
  intros ET EG Ec. remember (4 ^ Z.of_nat (S h))%Z as m eqn:Em.
  assert (Hq : (m = 4 ^ Z.of_nat h * 4)%Z) by (rewrite Em, Nat2Z.inj_succ, Z.pow_succ_r by apply Nat2Z.is_nonneg; ring).
  assert (Hp : (0 < 4 ^ Z.of_nat h)%Z) by (apply Z.pow_pos_nonneg; [reflexivity|apply Nat2Z.is_nonneg]).
  clear Em. generalize dependent (4 ^ Z.of_nat h)%Z. intros q Hq Hp.
  assert (Hm : (0 < m)%Z) by (rewrite Hq; apply Z.mul_pos_pos; [exact Hp|reflexivity]).
  assert (Hm0 : (m <> 0)%Z) by (intro Q; rewrite Q in Hm; discriminate).
  assert (E4 : (G1 mod 4 = G2 mod 4)%Z).
  { assert (M : forall a, ((a mod m) mod 4 = a mod 4)%Z).
    { intro a. rewrite Hq, (Z.mul_comm q 4), Z.rem_mul_r by (discriminate || exact Hp).
      rewrite (Z.mul_comm 4), Z.mod_add by discriminate. apply Z.mod_mod. discriminate. }
    rewrite <- (M G1), <- (M G2), EG. reflexivity. }
  pose proof (Z.div_mod G1 4 ltac:(discriminate)) as D1. pose proof (Z.div_mod G2 4 ltac:(discriminate)) as D2.
  pose proof (Z.div_mod T1 m Hm0) as A1. pose proof (Z.div_mod T2 m Hm0) as A2.
  pose proof (Z.div_mod G1 m Hm0) as B1. pose proof (Z.div_mod G2 m Hm0) as B2.
  pose proof (Z.div_mod c1 m Hm0) as C1. pose proof (Z.div_mod c2 m Hm0) as C2.
  assert (E : (T1 - 4 * (G1 / 4) + c1 = (T2 - 4 * (G2 / 4) + c2) + (T1 / m - T2 / m - G1 / m + G2 / m + c1 / m - c2 / m) * m)%Z).
  { rewrite ET, EG, Ec, E4 in *. clear ET EG Ec E4 Hq Hp Hm Hm0.
    generalize dependent (T1 / m)%Z. generalize dependent (T2 / m)%Z. generalize dependent (G1 / m)%Z.
    generalize dependent (G2 / m)%Z. generalize dependent (c1 / m)%Z. generalize dependent (c2 / m)%Z.
    generalize dependent (G1 / 4)%Z. generalize dependent (G2 / 4)%Z.
    generalize dependent (T2 mod m)%Z. generalize dependent (G2 mod m)%Z. generalize dependent (c2 mod m)%Z.
    generalize dependent (G2 mod 4)%Z.
    intros. lia. }
  rewrite E, Z.mod_add by exact Hm0. reflexivity.
Qed.
Lemma lastP_app u x : lastP (u ++ [x]) = x.
Proof. induction u as [|z u IH]; [reflexivity|]. cbn [app]. rewrite lastP_cons; [exact IH|]. destruct u; discriminate. Qed.
Lemma last_split w : w <> [] -> w = removelast w ++ [lastP w].
Proof.
  intro H. destruct (exists_last H) as [u [x ->]]. rewrite removelast_last, lastP_app. reflexivity.
Qed.
Definition isDb (x : ps) : bool := match x with pD => true | _ => false end.
Fixpoint okS (w : list ps) : option (N * N) :=
  match w with
  | [] => Some (1, 0)
  | x :: v =>
    match okS v with
    | None => None
    | Some (l, sl) =>
      match x with
      | pDp => match v with [] => Some (4 * l + 1, sl + 3 * l + 1) | _ => None end
      | pBp => match v with [] => Some (4 * l + 1, sl + l) | _ => None end
      | pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
      | pD => Some (4 * l + 1, sl + 3 * l)
      | pC => Some (4 * l + 1, sl + 2 * l)
      | pB => Some (4 * l + 1, sl + l - 1)
      end
    end
  end.
Definition okS1 (x : ps) (v : list ps) (r : option (N * N)) : option (N * N) :=
    match r with
    | None => None
    | Some (l, sl) =>
      match x with
      | pDp => match v with [] => Some (4 * l + 1, sl + 3 * l + 1) | _ => None end
      | pBp => match v with [] => Some (4 * l + 1, sl + l) | _ => None end
      | pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
      | pD => Some (4 * l + 1, sl + 3 * l)
      | pC => Some (4 * l + 1, sl + 2 * l)
      | pB => Some (4 * l + 1, sl + l - 1)
      end
    end.
Lemma okS_cons x v : okS (x :: v) = okS1 x v (okS v).
Proof. reflexivity. Qed.
Lemma Some_pair (a b c d : N) : Some (a, b) = Some (c, d) -> c = a /\ d = b.
Proof. intro H. injection H as E1 E2. split; symmetry; assumption. Qed.
Lemma okS_ok w : forall l sl, okS w = Some (l, sl) -> okW w /\ l = LpN (length w) /\ valW w + sl + 1 = l.
Proof.
  induction w as [|x v IH]; intros l sl H.
  - apply Some_pair in H as [-> ->]. split; [exact I|]. split; reflexivity.
  - rewrite okS_cons in H. unfold okS1 in H. destruct (okS v) as [[l0 sl0]|]; [|discriminate].
    destruct (IH l0 sl0 eq_refl) as (Hok & Hl & Hv). pose proof (LpN_pos (length v)).
    cbn [okW valW length]. rewrite LpN_S, <- Hl.
    destruct x.
    + destruct (N.leb_spec 1 sl0); [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp].
      split; [split; [exact Hok|lia]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + destruct v; [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|reflexivity]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + destruct v; [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|reflexivity]|]. split; lia.
Qed.
Lemma Tv_setLast u : Tv (u ++ [pDp]) = Tv (u ++ [pD]).
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app Tv]. rewrite IH, !length_app. reflexivity. Qed.
Lemma nfrz_NF w : NF w -> nfrz w = 0.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [nfrz]. rewrite Hx, IH. reflexivity. Qed.
Lemma nfrz_Dp u : NF u -> nfrz (u ++ [pDp]) = 1.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [app nfrz]. rewrite Hx, IH. reflexivity. Qed.
Lemma fzl_NF w : NF w -> fzl w = true.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. destruct w as [|y w]; [reflexivity|].
  change (nfz x && fzl (y :: w) = true). rewrite Hx, IH. reflexivity. Qed.
Lemma fzl_Dp u : NF u -> fzl (u ++ [pDp]) = true.
Proof. intro H. apply fzl_nfb. induction H as [|x w Hx _ IH]; [reflexivity|]. cbn. rewrite Hx, IH. reflexivity. Qed.
Lemma NF_app_inv u v : NF (u ++ v) -> NF u.
Proof. intro H. apply NF_app in H. exact (proj1 H). Qed.
Definition offR (F : fam) (h : N) : N := if isOdd F then (if h =? 1 then 1 else LpN (levF F) + 1) else 0.
Definition Kc (F : fam) (h : N) : Z :=
  (3 * Z.of_N (offR F h) - Z.of_N (baseF F) - Z.of_N h + 2 * Z.of_nat (levF F))%Z.
Lemma region_ok F h rr : famOK F -> rr < LpN (levF F) -> 1 <= rr ->
  (isOdd F = false -> h = 0) -> (isOdd F = true -> h = 0 \/ h = 1) ->
  hdF F (rr + offR F h) = h /\ rrF F (rr + offR F h) = rr /\ offF F (rr + offR F h) = Z.of_N (offR F h) /\
  rr + offR F h <= maxSN F.
Proof.
  intros HF Hr H1 He Ho. pose proof (LpN_pos (levF F)).
  unfold offF, hdF, rrF, offR. destruct (isOdd F) eqn:Eo.
  - destruct (Ho eq_refl) as [->| ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (rr + (LpN (levF F) + 1)) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN (levF F) + 1)) (LpN (levF F))); [lia|].
      destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
    + destruct (N.eqb_spec (rr + 1) 0); [lia|]. destruct (N.leb_spec (rr + 1) (LpN (levF F))); [|lia].
      destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
  - rewrite (He eq_refl). destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
Qed.
Lemma used_one_4 F s : famOK F -> s <= maxSN F -> 1 <= rrF F s -> rrF F s < LpN (levF F) ->
  rrF F (s - 1) = rrF F s - 1 -> hdF F (s - 1) = hdF F s -> 1 <= s ->
  fzl (blkN (levF F) (rrF F s)) = true -> lastP (blkN (levF F) (rrF F s)) <> pBp -> usedFN F s 1 = 4.
Proof.
  intros HF Hs H1 H2 E1 E2 Hs1 Hf Hl. unfold usedFN.
  rewrite (cells_fam F s HF Hs), (cells_fam F (s - 1) HF ltac:(lia)), E1, E2.
  pose proof (cost4_fzl (levF F) (rrF F s) ltac:(lia) Hf Hl). lia.
Qed.
