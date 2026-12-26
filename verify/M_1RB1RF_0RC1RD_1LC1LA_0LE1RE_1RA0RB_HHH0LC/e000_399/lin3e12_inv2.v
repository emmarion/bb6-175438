From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_ret lin3r20_jumpc lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_unit2.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope N_scope.
Definition isSome2 (a b : option (N * N)) : bool := match a, b with Some _, Some _ => true | _, _ => false end.
Definition tail3 (w : list ps) : option (list ps) :=
  match rev w with
  | pD :: pD :: pB :: ur => Some (rev ur)
  | _ => None
  end.
Lemma tail3_ok w u : tail3 w = Some u -> w = wNF u.
Proof.
  unfold tail3. intro H.
  destruct (rev w) as [|x1 r1] eqn:Er; [discriminate|]. destruct x1; try discriminate.
  destruct r1 as [|x2 r2]; [discriminate|]. destruct x2; try discriminate.
  destruct r2 as [|x3 ur]; [discriminate|]. destruct x3; try discriminate.
  injection H as <-. rewrite <- (rev_involutive w), Er. cbn [rev]. unfold wNF. rewrite <- !app_assoc. reflexivity.
Qed.
Definition LandB2 (P : nat) (r : N) : bool :=
  let Y := (Y1 P r + 4)%Z in let Yn := Z.to_N Y in let w := lowW Yn P in
  (r mod 4 =? 3) && (RloN2 P <=? r) && (0 <=? Y)%Z && (Y + 1 <=? 2 * 4 ^ Z.of_nat (S P))%Z && (Yn mod 4 =? 0) &&
  match tail3 w with
  | Some u => isSome2 (okS (wIn u)) (okS (wOut u))
  | None => false
  end.
Theorem LandB2_ok P r : LandB2 P r = true -> LandP2 P r.
Proof.
  unfold LandB2. cbv zeta. set (Y := (Y1 P r + 4)%Z). set (Yn := Z.to_N Y). set (w := lowW Yn P).
  intro H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2].
  apply andb_prop in H as [H H1]. apply andb_prop in H as [H H0].
  apply N.eqb_eq in H. apply N.leb_le in H0. apply Z.leb_le in H1. apply Z.leb_le in H2. apply N.eqb_eq in H3.
  destruct (tail3 w) as [u|] eqn:Et; [|discriminate].
  pose proof (tail3_ok w u Et) as Ew.
  destruct (okS (wIn u)) as [[l1 s1]|] eqn:E1; [|discriminate].
  destruct (okS (wOut u)) as [[l2 s2]|] eqn:E2; [|discriminate].
  split; [exact H|]. split; [exact H0|]. split; [exact H1|]. split; [fold Y; lia|]. split.
  - assert (E : (Y mod 4 = 0)%Z).
    { rewrite <- (Z2N.id Y H1). fold Yn. change 4%Z with (Z.of_N 4). rewrite <- N2Z.inj_mod, H3. reflexivity. }
    unfold Y in E. rewrite <- E. replace (Y1 P r + 4)%Z with (Y1 P r + 1 * 4)%Z by lia. rewrite Z.mod_add by lia. reflexivity.
  - exists u. fold Y Yn w. split; [exact Ew|]. split.
    + exact (proj1 (okS_ok _ _ _ E1)).
    + exact (proj1 (okS_ok _ _ _ E2)).
Qed.
Definition Wok2 (P h : nat) (c : Z) : bool :=
  let Ym := Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h) in
  let om := lowW Ym h in
  Nat.leb 3 h && Nat.leb h P && (c mod 4 =? 3)%Z && (Ym mod 4 =? 0) &&
  match tail3 om with
  | Some u =>
    match okS (wIn u), okS (wOut u) with
    | Some (_, s1), Some (_, s2) => (N.of_nat (P - h) <=? s1) && (N.of_nat (P - h) <=? s2)
    | _, _ => false
    end
  | None => false
  end.
Definition RangeZ2 (P : nat) (rz : Z) : Prop :=
  (Z.of_N (RloN2 P) <= rz /\ 0 <= AP P - (rz - 3) + 4 < 2 * 4 ^ Z.of_nat (S P))%Z.
Theorem Wok2_land P h c r : Wok2 P h c = true -> (Z.of_N r mod mZ h = c)%Z -> RangeZ2 P (Z.of_N r) -> LandP2 P r.
Proof.
  unfold Wok2. cbv zeta. set (Ym := Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h)). set (om := lowW Ym h).
  intros H Hres (Hlo & Hr1 & Hr2).
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1].
  apply andb_prop in H as [H H0].
  apply Nat.leb_le in H. apply Nat.leb_le in H0. apply Z.eqb_eq in H1. apply N.eqb_eq in H2.
  pose proof (mZ_pos h) as Hm.
  destruct (tail3 om) as [u|] eqn:Et; [|discriminate].
  pose proof (tail3_ok om u Et) as Eom.
  destruct (okS (wIn u)) as [[l1 s1]|] eqn:Ek1; [|discriminate].
  destruct (okS (wOut u)) as [[l2 s2]|] eqn:Ek2; [|discriminate].
  apply andb_prop in H3 as [Hs1 Hs2]. apply N.leb_le in Hs1, Hs2.
  assert (Hr4 : (Z.of_N r mod 4 = 3)%Z) by (rewrite <- (mod_mZ_4 h), Hres; exact H1).
  assert (Hd : (4 * (Z.of_N r / 4) = Z.of_N r - 3)%Z).
  { pose proof (Z.div_mod (Z.of_N r) 4 ltac:(lia)). lia. }
  assert (HY : (Y1 P r + 4 = AP P - (Z.of_N r - 3) + 4)%Z).
  { unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z. lia. }
  assert (HYm : ((Y1 P r + 4) mod mZ h = Z.of_N Ym)%Z).
  { unfold Ym. rewrite Z2N.id by (apply Z.mod_pos_bound; exact Hm).
    pose proof (window_res h (AP P) (AP P) (Z.of_N r) c 4 4 eq_refl) as W. fold (mZ h) in W.
    unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z.
    replace (AP P + 4 - (c - c mod 4))%Z with (AP P - 4 * (c / 4) + 4)%Z
      by (pose proof (Z.div_mod c 4 ltac:(lia)); lia).
    apply W; [|reflexivity].
    rewrite <- Hres. symmetry. apply Z.mod_mod. lia. }
  set (Yn := Z.to_N (Y1 P r + 4)).
  assert (HY0 : (0 <= Y1 P r + 4)%Z) by lia.
  assert (EYn : Z.of_N Yn = (Y1 P r + 4)%Z) by (unfold Yn; apply Z2N.id; exact HY0).
  assert (EmN : Z.of_N (4 ^ N.of_nat (S h)) = mZ h) by (unfold mZ; rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (HYnm : Yn mod 4 ^ N.of_nat (S h) = Ym).
  { apply N2Z.inj. rewrite N2Z.inj_mod, EmN, EYn. exact HYm. }
  split; [apply N2Z.inj; rewrite N2Z.inj_mod; exact Hr4|].
  split; [lia|]. split; [exact HY0|]. split; [lia|]. split.
  { assert (E : ((Y1 P r + 4) mod 4 = 0)%Z).
    { rewrite <- (mod_mZ_4 h), HYm. change 4%Z with (Z.of_N 4). rewrite <- N2Z.inj_mod, H2. reflexivity. }
    rewrite <- E. replace (Y1 P r + 4)%Z with (Y1 P r + 1 * 4)%Z by lia. rewrite Z.mod_add by lia. reflexivity. }
  fold Yn.
  assert (Elow : lowW Yn P = lowW (Yn / 4 ^ N.of_nat h) (P - h) ++ om).
  { replace P with ((P - h) + h)%nat at 1 by lia. rewrite lowW_app. f_equal.
    unfold om. rewrite <- HYnm. apply lowW_mod. }
  set (hi := lowW (Yn / 4 ^ N.of_nat h) (P - h)) in *.
  assert (Hhi : NF hi) by apply NF_lowW.
  assert (Lhi : length hi = (P - h)%nat) by apply lowW_length.
  exists (hi ++ u). split; [|split].
  - rewrite Elow, Eom. unfold wNF. rewrite app_assoc. reflexivity.
  - unfold wIn. rewrite <- app_assoc. apply (okS_ext_okW hi _ l1 s1 Hhi Ek1). rewrite Lhi. exact Hs1.
  - unfold wOut. rewrite <- app_assoc. apply (okS_ext_okW hi _ l2 s2 Hhi Ek2). rewrite Lhi. exact Hs2.
Qed.
Fixpoint crossSt2 (P : nat) (s n G : N) (Gs : list N) : list N * N * N * N :=
  match Gs with
  | [] => ([], s, n, G)
  | G2 :: Gs' =>
    let r := G - bOf (S P) s in
    let '(Bs, s', n', Ge) := crossSt2 P (exS2 P r) (exN2 P r) (G2 - 100) Gs' in
    (Bs ++ [6 + 3 * s + n], s', n', Ge)
  end.
Fixpoint CrossZ2 (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => (0 <= rz)%Z /\ LandP2 P (Z.to_N rz) /\ 4096 <= G2 /\ CrossZ2 P (gz G2 + 4 * rz - KR P) Gs'
  end.
Theorem e12_cross2 P : (1 <= P)%nat -> forall Gs s n G l0 rr, s <= 2 * LpN (S P) ->
  CrossZ2 P (Z.of_N G - Z.of_N (bOf (S P) s)) Gs ->
  let '(Bs, s', n', Ge) := crossSt2 P s n G Gs in
  s' <= 2 * LpN (S P) /\
  (Z.of_N Ge - Z.of_N (bOf (S P) s') = rAt (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))%Z /\
  (map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
     Z.of_N (6 + 3 * s + n) ::
       map (fun r => KU P + 6 - 3 * r)%Z (removelast (trR (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs)))) /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Proof.
  intro HP. induction Gs as [|G2 Gs IH]; intros s n G l0 rr Hs HC.
  - cbn [crossSt2 map rAt trR removelast rev app btoks flat_map ls trailR].
    split; [exact Hs|]. split; [reflexivity|]. split; [reflexivity|]. apply evstep_refl.
  - cbn [CrossZ2] in HC. destruct HC as (H0 & HL & HG2 & HC).
    assert (Hb : bOf (S P) s <= G) by lia.
    assert (Er : Z.to_N (Z.of_N G - Z.of_N (bOf (S P) s)) = G - bOf (S P) s) by lia.
    rewrite Er in HL.
    destruct (e12_unit2 P HP s n G G2 l0 (trailR Gs rr) Hs Hb HL HG2) as (Hs1 & _ & HU & HR & Run).
    cbn [crossSt2]. cbv zeta.
    set (r := G - bOf (S P) s) in *. set (s1 := exS2 P r) in *. set (n1 := exN2 P r) in *.
    assert (Erz : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z) by (unfold r; lia).
    assert (Enext : (gz G2 + 4 * (Z.of_N G - Z.of_N (bOf (S P) s)) - KR P = Z.of_N (G2 - 100) - Z.of_N (bOf (S P) s1))%Z).
    { rewrite Erz. unfold gz. lia. }
    rewrite Enext in HC.
    specialize (IH s1 n1 (G2 - 100) (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) rr Hs1 HC).
    destruct (crossSt2 P s1 n1 (G2 - 100) Gs) as [[[Bs s'] n'] Ge].
    destruct IH as (Hs' & HRl & HBl & Run2).
    split; [exact Hs'|]. split; [|split].
    + cbn [map rAt]. rewrite Enext. exact HRl.
    + cbn [map trR]. rewrite Enext.
      rewrite rev_app_distr. cbn [rev app map].
      assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
        by (intros x l Hl; destruct l; [contradiction|reflexivity]).
      rewrite ERL by apply trR_ne. cbn [map]. f_equal. rewrite HBl. f_equal.
      rewrite Erz. rewrite !N2Z.inj_add, !N2Z.inj_mul. fold s1 n1 in HU. change (Z.of_N 6) with 6%Z.
      change (Z.of_N 3) with 3%Z. lia.
    + cbn [trailR]. eapply evstep_trans; [exact Run|].
      rewrite btoks_app, ls_app3. cbn [btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
      exact Run2.
Qed.
