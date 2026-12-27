From L3 Require Import b2_to_r6_sym c0_to_c0_closure d40_to_r20_jumpc.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_ret lin3r20_jumpc lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi
 lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope N_scope.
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
    destruct x; cbn [okG1] in H; cbn [okG fex valW nfz offp]; try rewrite <- El; unfold idx.
    + destruct (N.leb_spec 1 s0); [|discriminate]. apply Some_pair in H as [-> ->]. repeat split; try assumption; lia.
    + apply Some_pair in H as [-> ->]. repeat split; try assumption; lia.
    + destruct (N.eqb_spec s0 0); [|discriminate]. apply Some_pair in H as [-> ->]. repeat split; try assumption; lia.
    + apply Some_pair in H as [-> ->]. repeat split; try assumption; lia.
    + apply Some_pair in H as [-> ->]. repeat split; try assumption; lia.
    + destruct (N.eqb_spec s0 0); [|discriminate]. apply Some_pair in H as [-> ->]. repeat split; try assumption; lia.
Qed.
Lemma okGS_ext u : NF u -> forall v l sl, okGS v = Some (l, sl) -> N.of_nat (length u) <= sl ->
  exists l' sl', okGS (u ++ v) = Some (l', sl') /\ sl <= sl' + N.of_nat (length u).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v l sl Hv Hlen.
  - exists l, sl. split; [exact Hv|]. cbn. lia.
  - cbn [length] in Hlen. destruct (IH v l sl Hv ltac:(lia)) as (l' & sl' & E & Hs).
    destruct (okGS_ok _ _ _ E) as (_ & _ & El & _). pose proof (LpN_pos (length (u ++ v))) as Hp. rewrite <- El in Hp.
    cbn [app okGS]. rewrite E. cbn [okG1 length].
    destruct x; cbn in Hx; try discriminate.
    + destruct (N.leb_spec 1 sl'); [|lia]. eexists _, _. split; [reflexivity|]. lia.
    + eexists _, _. split; [reflexivity|]. lia.
    + eexists _, _. split; [reflexivity|]. lia.
    + eexists _, _. split; [reflexivity|]. lia.
Qed.
Lemma okGS_ext_okG u v l sl : NF u -> okGS v = Some (l, sl) -> N.of_nat (length u) <= sl -> okG (u ++ v).
Proof.
  intros Hu Hv Hl. destruct (okGS_ext u Hu v l sl Hv Hl) as (l' & sl' & E & _). exact (proj1 (okGS_ok _ _ _ E)).
Qed.
Definition unfz (x : ps) : ps := match x with pDp => pD | pBp => pB | y => y end.
Definition psb (x y : ps) : bool :=
  match x, y with
  | lin3k_phi.pA, lin3k_phi.pA | pB, pB | pBp, pBp | pC, pC | pD, pD | pDp, pDp => true
  | _, _ => false
  end.
Fixpoint pseq (a b : list ps) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => psb x y && pseq a' b' | _, _ => false end.
Lemma pseq_ok a : forall b, pseq a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; try discriminate; [reflexivity|].
  cbn [pseq] in H. apply andb_prop in H as [H1 H2]. rewrite (IH b H2). destruct x, y; try discriminate; reflexivity.
Qed.
Lemma Tv_unfz v : Tv (map unfz v) = Tv v.
Proof. induction v as [|x v IH]; [reflexivity|]. cbn [map Tv]. rewrite length_map, IH. destruct x; reflexivity. Qed.
Definition uD (c : ucl) : Z := (Z.of_N (Tv (uvi c)) - Ev (uvi c))%Z.
Lemma land_low c P r Yn u vN : r mod 4 = ub c -> RloG c P <= r -> Yn mod 4 = 0 -> Yn < 2 * 4 ^ N.of_nat (S P) ->
  lowW Yn P = u ++ vN -> length vN = length (uvi c) -> Tv vN = Tv (uvi c) ->
  (Z.of_N Yn = Y1 P r + uD c)%Z -> okG (u ++ uvi c) -> okG (u ++ uvo c) ->
  LandW c P r u (4 ^ N.of_nat (S P) <=? Yn).
Proof.
  intros Hm Hlo H4 Hlt Ew Hl HT HY Hk1 Hk2.
  assert (Hnu : NF u).
  { pose proof (NF_lowW Yn P) as Hn. rewrite Ew in Hn. apply NF_app in Hn. exact (proj1 Hn). }
  assert (Hlen : length (u ++ uvi c) = P).
  { pose proof (lowW_length Yn P) as L. rewrite Ew in L. rewrite length_app in *. lia. }
  split; [exact Hm|]. split; [exact Hlo|]. split; [exact Hnu|]. split; [exact Hlen|]. split; [exact Hk1|].
  split; [exact Hk2|].
  rewrite (Ev_app u (uvi c) Hnu).
  pose proof (Tv_lowW Yn P) as E. rewrite Ew, Tv_app, H4, Hl, HT in E.
  set (M := 4 ^ N.of_nat (S P)) in *.
  assert (HM : (Z.of_N M = 4 ^ Z.of_nat (S P))%Z) by (unfold M; rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (HQ : (Z.of_N (4 ^ N.of_nat (length (uvi c))) = 4 ^ Z.of_nat (length (uvi c)))%Z)
    by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  rewrite <- HM, <- HQ. unfold uD in HY.
  assert (EY : Yn = Yn mod M + (if M <=? Yn then M else 0)).
  { assert (Mp : 0 < M) by (unfold M; apply N.neq_0_lt_0, N.pow_nonzero; (clear; lia)).
    destruct (N.leb_spec M Yn).
    - rewrite (N.mod_eq Yn M) by (clear - M Mp; lia). assert (Yn / M = 1) by (symmetry; apply N.div_unique with (r := Yn - M); (first [clear - H H4 HM Hlt M Mp; lia | clear - H M Mp; lia | lia])). (clear - E H H0 H4 HM Hlt Hm M Mp; (clear - E H H0 H4 HM Hlt Hm M Mp; nia)).
    - rewrite N.mod_small by (clear - H M Mp; lia). (clear - M Mp; lia). }
  set (Q := 4 ^ N.of_nat (length (uvi c))) in *.
  destruct (M <=? Yn); (first [clear - E EY H4 HM HY Hlt M Q; lia | clear - E EY H4 HY Hlt M Q; lia | lia]).
Qed.
Definition isS (o : option (N * N)) : bool := match o with Some _ => true | None => false end.
Lemma isS_okG w : isS (okGS w) = true -> okG w.
Proof. destruct (okGS w) as [[l s]|] eqn:E; [|discriminate]. intros _. exact (proj1 (okGS_ok _ _ _ E)). Qed.
Definition WokG (A : Z) (c : ucl) (P h : nat) (cres : Z) : bool :=
  let Ym := Z.to_N ((A + uD c - (cres - cres mod 4)) mod mZ h) in
  let om := lowW Ym h in let k := (h - length (uvi c))%nat in let u := firstn k om in
  Nat.leb h P && (cres mod 4 =? Z.of_N (ub c))%Z && (Ym mod 4 =? 0) &&
  pseq (skipn k om) (map unfz (uvi c)) &&
  match okGS (u ++ uvi c), okGS (u ++ uvo c) with
  | Some (_, s1), Some (_, s2) => (N.of_nat (P - h) <=? s1) && (N.of_nat (P - h) <=? s2)
  | _, _ => false
  end.
Definition RangeZG (c : ucl) (P : nat) (rz : Z) : Prop :=
  (Z.of_N (RloG c P) <= rz /\ 0 <= AP P - (rz - Z.of_N (ub c)) + uD c < 2 * 4 ^ Z.of_nat (S P))%Z.
Theorem WokG_land c P h cres r : WokG (AP P) c P h cres = true -> (Z.of_N r mod mZ h = cres)%Z ->
  RangeZG c P (Z.of_N r) -> LandG c P r.
Proof.
  unfold WokG. cbv zeta. set (Ym := Z.to_N ((AP P + uD c - (cres - cres mod 4)) mod mZ h)). set (om := lowW Ym h).
  set (k := (h - length (uvi c))%nat). set (u0 := firstn k om).
  intros H Hres (Hlo & Hr1 & Hr2).
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2].
  apply andb_prop in H as [H0 H1].
  apply Nat.leb_le in H0. apply Z.eqb_eq in H1. apply N.eqb_eq in H2. apply pseq_ok in H3.
  pose proof (mZ_pos h) as Hm.
  destruct (okGS (u0 ++ uvi c)) as [[l1 s1]|] eqn:Ek1; [|discriminate].
  destruct (okGS (u0 ++ uvo c)) as [[l2 s2]|] eqn:Ek2; [|discriminate].
  apply andb_prop in H4 as [Hs1 Hs2]. apply N.leb_le in Hs1, Hs2.
  assert (Hr4 : (Z.of_N r mod 4 = Z.of_N (ub c))%Z) by (rewrite <- (mod_mZ_4 h), Hres; exact H1).
  assert (Hr4N : r mod 4 = ub c).
  { apply N2Z.inj. rewrite N2Z.inj_mod. exact Hr4. }
  assert (Hd : (4 * (Z.of_N r / 4) = Z.of_N r - Z.of_N (ub c))%Z).
  { pose proof (Z.div_mod (Z.of_N r) 4 ltac:((clear - Hm; lia))). (clear - Hm Hr4 Hr4N Ym; lia). }
  assert (HY : (Y1 P r + uD c = AP P - (Z.of_N r - Z.of_N (ub c)) + uD c)%Z).
  { unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z. (clear - Hd Hm Hr4 Hr4N Ym; lia). }
  assert (HYm : ((Y1 P r + uD c) mod mZ h = Z.of_N Ym)%Z).
  { unfold Ym. rewrite Z2N.id by (apply Z.mod_pos_bound; exact Hm).
    pose proof (window_res h (AP P) (AP P) (Z.of_N r) cres (uD c) (uD c) eq_refl) as W. fold (mZ h) in W.
    unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z.
    replace (AP P + uD c - (cres - cres mod 4))%Z with (AP P - 4 * (cres / 4) + uD c)%Z
      by (pose proof (Z.div_mod cres 4 ltac:((clear - Hm; lia))); (clear - H Hd Hm Hr4N Ym; lia)).
    apply W; [|reflexivity].
    rewrite <- Hres. symmetry. apply Z.mod_mod. (clear - Hm; lia). }
  set (Yn := Z.to_N (Y1 P r + uD c)).
  assert (HY0 : (0 <= Y1 P r + uD c)%Z) by (clear - HY Hd Hm Hr1 Hr4N Ym; lia).
  assert (EYn : Z.of_N Yn = (Y1 P r + uD c)%Z) by (unfold Yn; apply Z2N.id; exact HY0).
  assert (EmN : Z.of_N (4 ^ N.of_nat (S h)) = mZ h) by (unfold mZ; rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (HYnm : Yn mod 4 ^ N.of_nat (S h) = Ym).
  { apply N2Z.inj. rewrite N2Z.inj_mod, EmN, EYn. exact HYm. }
  assert (HYn4 : Yn mod 4 = 0).
  { apply N2Z.inj. rewrite N2Z.inj_mod, EYn. change (Z.of_N 4) with 4%Z. rewrite <- (mod_mZ_4 h), HYm.
    change 4%Z with (Z.of_N 4). rewrite <- N2Z.inj_mod, H2. reflexivity. }
  assert (Elow : lowW Yn P = lowW (Yn / 4 ^ N.of_nat h) (P - h) ++ om).
  { replace P with ((P - h) + h)%nat at 1 by (clear - EmN H0 H2 HYn4 Ym Yn; (clear - EmN H0 H2 Ym Yn; lia)). rewrite lowW_app. f_equal.
    unfold om. rewrite <- HYnm. apply lowW_mod. }
  set (hi := lowW (Yn / 4 ^ N.of_nat h) (P - h)) in *.
  assert (Hhi : NF hi) by apply NF_lowW.
  assert (Lhi : length hi = (P - h)%nat) by apply lowW_length.
  assert (Eom : om = u0 ++ map unfz (uvi c)) by (unfold u0; rewrite <- H3; symmetry; apply firstn_skipn).
  exists (hi ++ u0), (4 ^ N.of_nat (S P) <=? Yn).
  apply (land_low c P r Yn (hi ++ u0) (map unfz (uvi c))); try assumption.
  - unfold RloG in *. (clear - Hlo Hm; lia).
  - assert (E : Z.of_N (2 * 4 ^ N.of_nat (S P)) = (2 * 4 ^ Z.of_nat (S P))%Z)
      by (rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z; reflexivity).
    (clear - EmN HY Hr2 Yn; lia).
  - rewrite Elow, Eom, app_assoc. reflexivity.
  - apply length_map.
  - apply Tv_unfz.
  - rewrite <- app_assoc. apply (okGS_ext_okG hi _ l1 s1 Hhi Ek1). rewrite Lhi. exact Hs1.
  - rewrite <- app_assoc. apply (okGS_ext_okG hi _ l2 s2 Hhi Ek2). rewrite Lhi. exact Hs2.
Qed.
Definition clsOK (cs : list ucl) : Prop := forall c, In c cs -> uOK c = true /\ ue c <= 4096 /\ URun c.
Fixpoint CrossG (cs : list ucl) (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => (0 <= rz)%Z /\ (exists c, In c cs /\ LandG c P (Z.to_N rz)) /\ 4096 <= G2 /\
                 CrossG cs P (gz G2 + 4 * rz - KR P) Gs'
  end.
Theorem eG_cross cs P : clsOK cs -> (1 <= P)%nat -> forall Gs s n G l0 rr, s <= 2 * LpN (S P) ->
  CrossG cs P (Z.of_N G - Z.of_N (bOf (S P) s)) Gs ->
  exists Bs s' n' Ge,
  s' <= 2 * LpN (S P) /\
  (Z.of_N Ge - Z.of_N (bOf (S P) s') = rAt (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))%Z /\
  (map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
     Z.of_N (6 + 3 * s + n) ::
       map (fun r => KU P + 6 - 3 * r)%Z (removelast (trR (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs)))) /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Proof.
  intros Hcs HP. induction Gs as [|G2 Gs IH]; intros s n G l0 rr Hs HC.
  - exists (@nil N), s, n, G. cbn [map rAt trR removelast rev app btoks flat_map ls trailR].
    split; [exact Hs|]. split; [reflexivity|]. split; [reflexivity|]. apply evstep_refl.
  - cbn [CrossG] in HC. destruct HC as (H0 & (c & Hin & HL) & HG2 & HC).
    destruct (Hcs c Hin) as (Hok & He & Hrun).
    assert (Hb : bOf (S P) s <= G) by lia.
    assert (Er : Z.to_N (Z.of_N G - Z.of_N (bOf (S P) s)) = G - bOf (S P) s) by lia.
    rewrite Er in HL.
    destruct (eG_unit c P Hok Hrun HP s n G G2 l0 (trailR Gs rr) Hs Hb HL HG2) as (s1 & n1 & Hs1 & _ & HU & HR & Run).
    set (r := G - bOf (S P) s) in *.
    assert (Erz : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z) by (unfold r; lia).
    assert (Enext : (gz G2 + 4 * (Z.of_N G - Z.of_N (bOf (S P) s)) - KR P = Z.of_N (G2 - ue c) - Z.of_N (bOf (S P) s1))%Z).
    { rewrite Erz. unfold gz. lia. }
    rewrite Enext in HC.
    destruct (IH s1 n1 (G2 - ue c) (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) rr Hs1 HC)
      as (Bs & s' & n' & Ge & Hs' & HRl & HBl & Run2).
    exists (Bs ++ [6 + 3 * s + n]), s', n', Ge.
    split; [exact Hs'|]. split; [|split].
    + cbn [map rAt]. rewrite Enext. exact HRl.
    + cbn [map trR]. rewrite Enext.
      rewrite rev_app_distr. cbn [rev app map].
      assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
        by (intros x l Hl; destruct l; [contradiction|reflexivity]).
      rewrite ERL by apply trR_ne. cbn [map]. f_equal. rewrite HBl. f_equal.
      rewrite Erz. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
      change (Z.of_N 3) with 3%Z. lia.
    + cbn [trailR]. eapply evstep_trans; [exact Run|].
      rewrite btoks_app, ls_app3. cbn [btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
      exact Run2.
Qed.
