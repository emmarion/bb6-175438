(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e9_to_e16_pi r_to_t_count.
From L3 Require lin3e15_ucls lin3e17_word lin3e9_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e17_val.
Import lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train.
Local Open Scope N_scope.
Fixpoint dtsN (p : nat) : list N := match p with O => [] | S p' => 6 * lin3e0_fastphi.LpF p' :: dtsN p' end.
Lemma dtsN_length p : length (dtsN p) = p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN length]. rewrite IH. reflexivity. Qed.
Lemma dts_train P r : (1 <= P)%nat ->
  trainR (lin3e12_place.dtr P) (mk6 *> [S0]^^6 *> r) = trainR (map N.to_nat (dtsN P)) r.
Proof.
  intro HP. destruct P as [|P]; [lia|]. clear HP. induction P as [|p IH].
  - reflexivity.
  - rewrite lin3e12_place.dtr_S. cbn [dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (6 * N.of_nat (Lp (S p)))) with (6 * Lp (S p))%nat by lia. rewrite IH. reflexivity.
Qed.
End lin3e17_val.

Module lin3e15_cross.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls Znumtheory.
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
    - rewrite (N.mod_eq Yn M) by (clear - M Mp; lia). assert (Yn / M = 1) by (symmetry; apply N.div_unique with (r := Yn - M); (first [clear - H H4 HM Hlt M Mp; lia | clear - H M Mp; lia | lia])). (clear - E H H0 H4 HM Hlt Hm M Mp; (clear - H0;nia)).
    - rewrite N.mod_small by (clear - H M Mp; lia). (clear - M Mp; lia). }
  set (Q := 4 ^ N.of_nat (length (uvi c))) in *.
  destruct (M <=? Yn); (first [clear - HY E EY;lia | clear - E EY H4 HY Hlt M Q; lia | lia]).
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
Theorem WokG_word c P h cres r : WokG (AP P) c P h cres = true -> (Z.of_N r mod mZ h = cres)%Z ->
  RangeZG c P (Z.of_N r) -> let Yn := Z.to_N (Y1 P r + uD c) in
  LandW c P r (firstn (P - length (uvi c)) (lowW Yn P)) (4 ^ N.of_nat (S P) <=? Yn).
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
  { replace P with ((P - h) + h)%nat at 1 by (clear - EmN H0 H2 HYn4 Ym Yn; (clear - H0;lia)). rewrite lowW_app. f_equal.
    unfold om. rewrite <- HYnm. apply lowW_mod. }
  set (hi := lowW (Yn / 4 ^ N.of_nat h) (P - h)) in *.
  assert (Hhi : NF hi) by apply NF_lowW.
  assert (Lhi : length hi = (P - h)%nat) by apply lowW_length.
  assert (Eom : om = u0 ++ map unfz (uvi c)) by (unfold u0; rewrite <- H3; symmetry; apply firstn_skipn).
  assert (Eu : firstn (P - length (uvi c)) (lowW Yn P) = hi ++ u0).
  { rewrite Elow, Eom, app_assoc.
    assert (L : length (hi ++ u0) = (P - length (uvi c))%nat).
    { pose proof (lowW_length Yn P) as Ly. rewrite Elow, Eom, !length_app, length_map in Ly. rewrite length_app. clear - Ly. lia. }
    rewrite <- L, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity. }
  fold Yn. rewrite Eu.
  apply (land_low c P r Yn (hi ++ u0) (map unfz (uvi c))); try assumption.
  - unfold RloG in *. (clear - Hlo Hm; lia).
  - (clear - EmN HY Hr2 Yn; lia).
  - rewrite Elow, Eom, app_assoc. reflexivity.
  - apply length_map.
  - apply Tv_unfz.
  - rewrite <- app_assoc. apply (okGS_ext_okG hi _ l1 s1 Hhi Ek1). rewrite Lhi. exact Hs1.
  - rewrite <- app_assoc. apply (okGS_ext_okG hi _ l2 s2 Hhi Ek2). rewrite Lhi. exact Hs2.
Qed.
Theorem WokG_land c P h cres r : WokG (AP P) c P h cres = true -> (Z.of_N r mod mZ h = cres)%Z ->
  RangeZG c P (Z.of_N r) -> LandG c P r.
Proof. intros W E R. eexists _, _. exact (WokG_word c P h cres r W E R). Qed.
Definition clsOK (cs : list ucl) : Prop := forall c, In c cs -> uOK c = true /\ ue c <= 4096 /\ URun c.
Definition CrossG (c : ucl) (P : nat) (r : Z) (gs : list N) :=
 Forall (fun g=>4096<=g) gs /\
 Forall (fun x=>(0<=x)%Z /\ LandG c P (Z.to_N x))
        (removelast (trR (KR P) r (map gz gs))).
End lin3e15_cross.

Module lin3e17_abs.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3r20_round lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e15_cross
 lin3e17_word.
Local Open Scope N_scope.
Inductive Land (P : nat) (T : Z) : list ps -> Prop :=
  | LGen u y : NF u -> nfz y = true -> okG (u ++ [y]) -> length (u ++ [y]) = P -> Ev (u ++ [y]) = T ->
               Land P T (u ++ [pinc y; pB])
  | LEnt u : NF u -> okG (u ++ [pB; pDp]) -> length (u ++ [pB; pDp]) = P -> Ev (u ++ [pB; pDp]) = T ->
             Land P T (u ++ [pC; pB; pB]).
Lemma idx_ge1_cons x v : nfz x = true -> okG (x :: v) -> 1 <= idx (x :: v).
Proof.
  intros Hx Hok. cbn [okG] in Hok. rewrite (idx_cons x v Hx (okG_fex v (proj1 Hok))).
  pose proof (LpN_pos (length v)). destruct x; cbn in Hx; try discriminate; cbn [offp]; lia.
Qed.
Lemma Land_props P T Z : (2 <= P)%nat -> Land P T Z ->
  okG Z /\ length Z = S P /\ 1 <= idx Z /\ Ev Z = (4 * T - 8)%Z.
Proof.
  intros HP [u y Hu Hy Hok Hl HE | u Hu Hok Hl HE].
  - destruct (okG_gen u y Hu Hy Hok) as [K1 K2]. rewrite Hl in K2.
    split; [exact K1|]. split; [exact K2|]. split; [|rewrite (Ev_gen u y Hu Hy), HE; reflexivity].
    destruct u as [|x u]; [cbn in Hl; lia|]. inversion Hu as [|? ? Hx Hu']; subst.
    exact (idx_ge1_cons x _ Hx K1).
  - destruct (okG_ent u Hu Hok) as [K1 K2]. rewrite Hl in K2.
    split; [exact K1|]. split; [exact K2|]. split; [|rewrite (Ev_ent u Hu), HE; reflexivity].
    pose proof (idx_app_ge u [pC; pB; pB] Hu) as Hi.
    assert (E : idx [pC; pB; pB] = 38) by reflexivity. lia.
Qed.
Theorem mark P hb w Z G (h : nat) l n rr : okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  6 <= G -> (4 <= h)%nat -> Land P (Ev w - Z.of_N (G - 2)) Z ->
  exists n', N.of_nat n' + cellsW Z = N.of_nat n + cellsW w + G + 4 /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l n' (reg hb Z) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hw Lw HP H1 HG Hh HL.
  assert (I3 := idx3 w (okG_fex w Hw)). rewrite Lw in I3.
  destruct HL as [u y Hu Hy Hok Hl HE | u Hu Hok Hl HE].
  - set (X := u ++ [y]) in *.
    assert (H1X : 1 <= idx X).
    { pose proof (idx_app_ge u [y] Hu) as Hi. fold X in Hi.
      assert (1 <= idx [y]) by (destruct y; cbn in Hy; try discriminate; vm_compute; discriminate). lia. }
    destruct (wjump P hb w X (G - 2) G l n (mk6 *> [S0]^^(N.to_nat (N.of_nat h)) *> rr) Hw Hok Lw Hl H1 H1X
                ltac:(lia) ltac:(lia) ltac:(lia)) as [Hle Rj].
    replace (G - (G - 2)) with 2 in Rj by lia.
    pose proof (cont_gen hb u y (N.of_nat h) l (3 * N.to_nat (idx w - idx X) + n) rr Hu Hy ltac:(lia)) as Rc.
    fold X in Rc.
    assert (I3X := idx3 X (okG_fex X Hok)). rewrite Hl in I3X.
    exists (3 + (3 * N.to_nat (idx w - idx X) + n))%nat. split.
    + rewrite (cells_gen u y Hy). fold X. lia.
    + rewrite Nat2N.id in Rj, Rc. replace (N.to_nat (N.of_nat h - 4)) with (h - 4)%nat in Rc by lia.
      eapply evstep_progress_trans; [exact Rj|]. exact Rc.
  - set (X := u ++ [pB; pDp]) in *.
    assert (H1X : 1 <= idx X).
    { pose proof (idx_app_ge u [pB; pDp] Hu) as Hi. fold X in Hi.
      assert (E : idx [pB; pDp] = 12) by reflexivity. lia. }
    destruct (wjump P hb w X (G - 2) G l n (mk6 *> [S0]^^(N.to_nat (N.of_nat h)) *> rr) Hw Hok Lw Hl H1 H1X
                ltac:(lia) ltac:(lia) ltac:(lia)) as [Hle Rj].
    replace (G - (G - 2)) with 2 in Rj by lia.
    pose proof (cont_ent hb u (N.of_nat h) l (3 * N.to_nat (idx w - idx X) + n) rr Hu ltac:(lia)) as Rc.
    fold X in Rc.
    assert (I3X := idx3 X (okG_fex X Hok)). rewrite Hl in I3X.
    exists (6 + (3 * N.to_nat (idx w - idx X) + n))%nat. split.
    + rewrite (cells_ent u). fold X. lia.
    + rewrite Nat2N.id in Rj, Rc. replace (N.to_nat (N.of_nat h - 4)) with (h - 4)%nat in Rc by lia.
      eapply evstep_progress_trans; [exact Rj|]. exact Rc.
Qed.
Inductive Abs : nat -> list ps -> N -> list N -> list ps -> N -> Prop :=
  | Abs0 P w G : Abs P w G [] w G
  | AbsS P w G h hs Z Zf Gf : 6 <= G -> 4 <= h -> Land P (Ev w - Z.of_N (G - 2)) Z ->
      Abs (S P) Z (h - 4) hs Zf Gf -> Abs P w G (h :: hs) Zf Gf.
Fixpoint absT (T : Z) (G : N) (hs : list N) : Z :=
  match hs with [] => T | h :: hs' => absT (4 * (T - Z.of_N (G - 2)) - 8) (h - 4) hs' end.
Fixpoint absQ (G : N) (hs : list N) : N :=
  match hs with [] => 0 | h :: hs' => G + 4 + absQ (h - 4) hs' end.
Theorem abs_run P w G hs Zf Gf : Abs P w G hs Zf Gf -> forall hb l n rr,
  okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  okG Zf /\ length Zf = (P + length hs)%nat /\ 1 <= idx Zf /\ Ev Zf = absT (Ev w) G hs /\
  exists n', N.of_nat n' + cellsW Zf = N.of_nat n + cellsW w + absQ G hs /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
    cfgR l n' (reg hb Zf) (tc t1 *> [S0]^^(N.to_nat Gf) *> rr).
Proof.
  induction 1 as [P w G | P w G h hs Z Zf Gf HG Hh HL HA IH]; intros hb l n rr Hw Lw HP H1.
  - split; [exact Hw|]. split; [cbn [length]; lia|]. split; [exact H1|]. split; [reflexivity|].
    exists n. split; [cbn [absQ]; lia|]. apply evstep_refl.
  - destruct (Land_props P _ Z HP HL) as (KZ & LZ & IZ & EZ).
    destruct (mark P hb w Z G (N.to_nat h) l n (trainR (map N.to_nat hs) rr) Hw Lw HP H1 HG ltac:(lia) HL) as (n1 & Q1 & R1).
    destruct (IH hb l n1 rr KZ LZ ltac:(lia) IZ) as (K & L & I & E & n2 & Q2 & R2).
    split; [exact K|]. split; [cbn [length]; lia|]. split; [exact I|].
    split; [cbn [absT]; rewrite E, EZ; reflexivity|].
    exists n2. split; [cbn [absQ]; lia|].
    cbn [map trainR]. eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (N.to_nat h - 4)%nat with (N.to_nat (h - 4)) by lia. exact R2.
Qed.
Definition isBb (x : ps) : bool := match x with pB => true | _ => false end.
Definition tchk (P : nat) (T : Z) : bool :=
  ((0 <=? T)%Z && (Z.to_N T mod 4 =? 0) && (Z.to_N T <? 4 ^ N.of_nat (S P)))%bool.
Fixpoint lowU (h : nat) (T : N) (acc : list ps) : list ps :=
  match h with O => acc | S h' => lowU h' (T / 4) (pairOf (T mod 4) :: acc) end.
Lemma div4_pow T k : (4 * T) / 4 ^ N.of_nat (S k) = T / 4 ^ N.of_nat k.
Proof.
  rewrite Nat2N.inj_succ, N.pow_succ_r'. apply N.div_mul_cancel_l; [|lia]. apply N.pow_nonzero. lia.
Qed.
Lemma lowW_snoc h : forall T, lowW (4 * T) (S h) = lowW (4 * (T / 4)) h ++ [pairOf (T mod 4)].
Proof.
  induction h as [|h IH]; intro T.
  - cbn [lowW app]. rewrite (div4_pow T 0). cbn. rewrite N.div_1_r. reflexivity.
  - change (lowW (4 * T) (S (S h))) with (pairOf ((4 * T / 4 ^ N.of_nat (S (S h))) mod 4) :: lowW (4 * T) (S h)).
    rewrite IH. change (lowW (4 * (T / 4)) (S h)) with
      (pairOf ((4 * (T / 4) / 4 ^ N.of_nat (S h)) mod 4) :: lowW (4 * (T / 4)) h).
    cbn [app]. f_equal. rewrite !div4_pow. rewrite N.div_div by (try lia; apply N.pow_nonzero; lia).
    rewrite (Nat2N.inj_succ h), N.pow_succ_r'. reflexivity.
Qed.
Lemma lowU_spec h : forall T acc, lowU h T acc = lowW (4 * T) h ++ acc.
Proof.
  induction h as [|h IH]; intros T acc; [reflexivity|].
  cbn [lowU]. rewrite IH, lowW_snoc, <- app_assoc. reflexivity.
Qed.
Lemma lowW_div4 h : forall T, lowW T h = lowW (4 * (T / 4)) h.
Proof.
  induction h as [|h IH]; intro T; [reflexivity|]. cbn [lowW]. rewrite <- IH. f_equal. f_equal.
  rewrite div4_pow. rewrite Nat2N.inj_succ, N.pow_succ_r', N.div_div by (try lia; apply N.pow_nonzero; lia).
  reflexivity.
Qed.
Lemma lowW_fast T h : lowU h (T / 4) [] = lowW T h.
Proof. rewrite lowU_spec, app_nil_r. symmetry. apply lowW_div4. Qed.
Definition landF (P : nat) (T : Z) : option (list ps) :=
  let W := lowU P (Z.to_N T / 4) [] in
  if (tchk P T && isS (okGS W))%bool then Some (removelast W ++ [pinc (lastP W); pB])
  else
    let W4 := lowU P (Z.to_N (T + 4) / 4) [] in
    let u2 := removelast W4 in let u := removelast u2 in
    if (tchk P (T + 4) && isDb (lastP W4) && isBb (lastP u2) && isS (okGS (u ++ [pB; pDp])))%bool
    then Some (u ++ [pC; pB; pB]) else None.
Lemma Ev_NF w : NF w -> Ev w = Z.of_N (Tv w).
Proof.
  intro H. unfold Ev. rewrite (nfrz_NF w H). pose proof (fex_app w [] H) as E. rewrite app_nil_r in E. rewrite E.
  cbn [fex]. lia.
Qed.
Lemma tchk_Tv P T : tchk P T = true -> Z.of_N (Tv (lowW (Z.to_N T) P)) = T.
Proof.
  unfold tchk. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply N.eqb_eq in H2. apply N.ltb_lt in H3.
  pose proof (Tv_lowW (Z.to_N T) P) as E. rewrite H2, (N.mod_small _ _ H3) in E. lia.
Qed.
Theorem landF_ok P T Z : (2 <= P)%nat -> landF P T = Some Z -> Land P T Z.
Proof.
  intros HP. unfold landF. cbv zeta. rewrite !lowW_fast.
  set (W := lowW (Z.to_N T) P). set (W4 := lowW (Z.to_N (T + 4)) P).
  destruct (tchk P T && isS (okGS W))%bool eqn:E1.
  - intro E. injection E as <-. apply andb_prop in E1 as [Ht Hk].
    assert (LW : length W = P) by apply lowW_length.
    assert (HWne : W <> []) by (intro E; rewrite E in LW; cbn in LW; lia).
    pose proof (last_split W HWne) as ES. pose proof (NF_lowW (Z.to_N T) P) as HN. fold W in HN.
    rewrite ES in HN. apply NF_app in HN as [Hu Hy]. apply Forall_inv in Hy. rename Hy into Hy'.
    pose proof (isS_okG W Hk) as Hok.
    assert (EvW : Ev W = T) by (rewrite (Ev_NF W (NF_lowW _ _)); exact (tchk_Tv P T Ht)).
    rewrite ES in Hok, LW, EvW. exact (LGen P T _ _ Hu Hy' Hok LW EvW).
  - destruct (tchk P (T + 4) && isDb (lastP W4) && isBb (lastP (removelast W4)) &&
              isS (okGS (removelast (removelast W4) ++ [pB; pDp])))%bool eqn:E2; [|discriminate].
    intro E. injection E as <-.
    apply andb_prop in E2 as [E2 Hk]. apply andb_prop in E2 as [E2 HB]. apply andb_prop in E2 as [Ht HD].
    assert (LW : length W4 = P) by apply lowW_length.
    assert (HWne : W4 <> []) by (intro E; rewrite E in LW; cbn in LW; lia).
    pose proof (last_split W4 HWne) as ES.
    assert (EL : lastP W4 = pD) by (destruct (lastP W4); cbn in HD; try discriminate; reflexivity).
    rewrite EL in ES.
    set (u2 := removelast W4) in *.
    assert (Lu2 : length u2 = (P - 1)%nat).
    { rewrite ES in LW. rewrite length_app in LW. cbn [length] in LW. lia. }
    assert (Hu2ne : u2 <> []) by (intro E; rewrite E in Lu2; cbn in Lu2; lia).
    pose proof (last_split u2 Hu2ne) as ES2.
    assert (EL2 : lastP u2 = pB) by (destruct (lastP u2); cbn in HB; try discriminate; reflexivity).
    rewrite EL2 in ES2.
    set (u := removelast u2) in *.
    pose proof (NF_lowW (Z.to_N (T + 4)) P) as HN. fold W4 in HN. rewrite ES in HN.
    apply NF_app in HN as [Hu2 _]. assert (Hu2' := Hu2). rewrite ES2 in Hu2'. apply NF_app in Hu2' as [Hu _].
    pose proof (isS_okG _ Hk) as Hok.
    assert (EX : u ++ [pB; pDp] = u2 ++ [pDp]) by (rewrite ES2, <- app_assoc; reflexivity).
    assert (LX : length (u ++ [pB; pDp]) = P).
    { rewrite EX, length_app. cbn [length]. lia. }
    assert (EvX : Ev (u ++ [pB; pDp]) = T).
    { rewrite EX. unfold Ev. rewrite (Tv_setLast u2), <- ES, (nfrz_Dp u2 Hu2), (fex_app u2 [pDp] Hu2).
      pose proof (tchk_Tv P (T + 4) Ht) as E. fold W4 in E. cbn [fex nfz length LpN]. lia. }
    exact (LEnt P T u Hu Hok LX EvX).
Qed.
Fixpoint absF (P : nat) (T : Z) (w : list ps) (G : N) (hs : list N) : option (list ps * N) :=
  match hs with
  | [] => Some (w, G)
  | h :: hs' =>
    if ((6 <=? G) && (4 <=? h))%bool then
      match landF P (T - Z.of_N (G - 2)) with
      | Some Z => absF (S P) (4 * (T - Z.of_N (G - 2)) - 8) Z (h - 4) hs'
      | None => None
      end
    else None
  end.
Theorem absF_ok hs : forall P w G Zf Gf, (2 <= P)%nat -> absF P (Ev w) w G hs = Some (Zf, Gf) -> Abs P w G hs Zf Gf.
Proof.
  induction hs as [|h hs IH]; intros P w G Zf Gf HP E.
  - cbn in E. injection E as <- <-. constructor.
  - cbn [absF] in E. destruct ((6 <=? G) && (4 <=? h))%bool eqn:Eb; [|discriminate].
    apply andb_prop in Eb as [HG Hh]. apply N.leb_le in HG. apply N.leb_le in Hh.
    destruct (landF P (Ev w - Z.of_N (G - 2))) as [Z|] eqn:EL; [|discriminate].
    pose proof (landF_ok P _ Z HP EL) as HL.
    destruct (Land_props P _ Z HP HL) as (_ & _ & _ & EZ).
    rewrite <- EZ in E. exact (AbsS P w G h hs Z Zf Gf HG Hh HL (IH (S P) Z _ Zf Gf ltac:(lia) E)).
Qed.
Theorem e17_absorb P w G hs Zf Gf hb l n rr : (2 <= P)%nat -> okG w -> length w = P -> 1 <= idx w ->
  absF P (Ev w) w G hs = Some (Zf, Gf) ->
  okG Zf /\ length Zf = (P + length hs)%nat /\ 1 <= idx Zf /\ Ev Zf = absT (Ev w) G hs /\
  exists n', N.of_nat n' + cellsW Zf = N.of_nat n + cellsW w + absQ G hs /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
    cfgR l n' (reg hb Zf) (tc t1 *> [S0]^^(N.to_nat Gf) *> rr).
Proof.
  intros HP Hw Lw H1 E. exact (abs_run P w G hs Zf Gf (absF_ok hs P w G Zf Gf HP E) hb l n rr Hw Lw HP H1).
Qed.
End lin3e17_abs.

Module lin3e17_ddj.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word.
Local Open Scope nat_scope.
Definition ddLd : list nat := [1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0].
Definition itLd : list nat := [0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 2; 0].
Lemma ddj_word hb u : NF u ->
  ddcontact (reg hb (u ++ [pB; pDp; pB])) = Some (enc ([2] ++ (hdd hb :: dg u) ++ ddLd)).
Proof.
  intro Hu. unfold reg. set (w := u ++ [pB; pDp; pB]).
  change (enc ((2 :: [hdd hb]) ++ dg w ++ [0])) with (Tp :: T1 :: enc ([hdd hb] ++ dg w ++ [0])).
  cbn [ddcontact]. rewrite enc_app. change [3] with (stk [1]). rewrite (sw01 [hdd hb] [1] _ (hdd_le hb)).
  rewrite enc_app.
  assert (Hnb : ~ In pBp w).
  { unfold w. intro Hi. apply in_app_or in Hi as [Hi|[Hi|[Hi|[Hi|[]]]]]; try discriminate. exact (NF_noBp u Hu Hi). }
  rewrite (sw_pairs w ([1] ++ [hdd hb]) _ ltac:(discriminate) Hnb).
  unfold w. rewrite (rndc_NF_nc u Hu [pB; pDp; pB] false [pBp; lin3k_phi.pA; pB] true eq_refl).
  rewrite addLast_false. cbn [enc dt app sweepE]. rewrite dg_app. cbn [dg pdig app].
  set (V' := [1; hdd hb] ++ dg u ++ [1; 2; 1; 0; 1]).
  replace (1 :: hdd hb :: dg u ++ [1; 2; 1; 0; 1; 1]) with (V' ++ [1])
    by (unfold V'; cbn [app]; rewrite <- !app_assoc; reflexivity).
  rewrite stk_snoc. cbn [ddend Nat.add].
  replace (2 :: 2 :: 2 :: 3 :: 4 :: stk V') with (stk (V' ++ [2; 1; 0; 0; 0]))
    by (unfold stk; rewrite map_app, rev_app_distr; reflexivity).
  rewrite walk_stk by (try reflexivity; unfold V'; discriminate).
  f_equal. cbn [tl0]. change [Tp; T1; T0] with (enc [2; 0]). rewrite <- enc_app. f_equal.
  unfold V', ddLd. cbn [app inc_head]. rewrite <- !app_assoc. reflexivity.
Qed.
Definition mkp (a b : nat) : ps :=
  match a, b with O, O => pC | O, _ => pD | _, O => lin3k_phi.pA | _, _ => pB end.
Fixpoint shp (d : nat) (u : list ps) : list ps :=
  match u with [] => [] | x :: u' => mkp d (phi_ x) :: shp (plo x) u' end.
Fixpoint lastlo (d : nat) (u : list ps) : nat := match u with [] => d | x :: u' => lastlo (plo x) u' end.
Lemma shp_length u : forall d, length (shp d u) = length u.
Proof. induction u as [|x u IH]; intro d; [reflexivity|]. cbn [shp length]. rewrite IH. reflexivity. Qed.
Lemma shp_NF u : forall d, NF (shp d u).
Proof.
  induction u as [|x u IH]; intro d; [constructor|]. cbn [shp]. constructor; [|apply IH].
  destruct d as [|d]; destruct (phi_ x); reflexivity.
Qed.
Lemma lastlo_le u : forall d, (d <= 1)%nat -> NF u -> (lastlo d u <= 1)%nat.
Proof.
  induction u as [|x u IH]; intros d Hd Hu; [exact Hd|]. inversion Hu as [|? ? Hx Hu']; subst. cbn [lastlo].
  apply IH; [|exact Hu']. destruct x; cbn in Hx; try discriminate; cbn; lia.
Qed.
Lemma shp_dg u : forall d, (d <= 1)%nat -> NF u -> d :: dg u = dg (shp d u) ++ [lastlo d u].
Proof.
  induction u as [|x u IH]; intros d Hd Hu; [reflexivity|]. inversion Hu as [|? ? Hx Hu']; subst.
  cbn [dg shp lastlo]. rewrite <- app_assoc.
  assert (Hl : (plo x <= 1)%nat) by (destruct x; cbn in Hx; try discriminate; cbn; lia).
  rewrite <- (IH (plo x) Hl Hu').
  destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia; reflexivity.
Qed.
Theorem Tv_shp u : forall d, (d <= 1)%nat -> NF u ->
  (2 * Tv (shp d u) + Tv u + 4 + 4 * N.of_nat (lastlo d u) = 4 * 4 ^ N.of_nat (length u) * (N.of_nat d + 1))%N.
Proof.
  induction u as [|x u IH]; intros d Hd Hu.
  - cbn [shp Tv lastlo length]. change (4 ^ N.of_nat 0)%N with 1%N. lia.
  - inversion Hu as [|? ? Hx Hu']; subst.
    assert (Hl : (plo x <= 1)%nat) by (destruct x; cbn in Hx; try discriminate; cbn; lia).
    specialize (IH (plo x) Hl Hu').
    cbn [shp Tv lastlo length]. rewrite shp_length.
    rewrite (Nat2N.inj_succ (length u)), N.pow_succ_r' in *.
    destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia;
      cbn [mkp phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Definition wEof (hb : bool) (u : list ps) : list ps :=
  shp (hdd hb) u ++ [mkp (lastlo (hdd hb) u) 0; pD; pC; pD; pC; pDp].
Lemma hdd_le1 hb : (hdd hb <= 1)%nat.
Proof. destruct hb; cbn; lia. Qed.
Lemma wE_dg hb u : NF u -> (hdd hb :: dg u) ++ itLd = dg (wEof hb u) ++ [0].
Proof.
  intro Hu. unfold wEof, itLd. rewrite (shp_dg u (hdd hb) (hdd_le1 hb) Hu), dg_app, <- !app_assoc.
  f_equal. pose proof (lastlo_le u (hdd hb) (hdd_le1 hb) Hu) as Hl.
  destruct (lastlo (hdd hb) u) as [|[|k]]; try lia; reflexivity.
Qed.
Lemma wE_length hb u : length (wEof hb u) = (length u + 6)%nat.
Proof. unfold wEof. rewrite length_app, shp_length. reflexivity. Qed.
Theorem e17_ddj_iter hb u g l n rr : NF u -> okG (wEof hb u) -> (62 <= n)%N -> (4100 <= g)%N ->
  cfgR l (N.to_nat n) (reg hb (u ++ [pB; pDp; pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
  cfgR l (N.to_nat (n + 9)%N) (enc (fst (phiFN (FE (length u + 6) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g - 4)%N) *> rr).
Proof.
  intros Hu Hok Hn Hg.
  rewrite (lpow_split 4%N g) by lia.
  pose proof (dd_sound _ _ l (N.to_nat n) ([S0]^^(N.to_nat (g - 4)%N) *> rr) (ddj_word hb u Hu)) as R1.
  eapply progress_evstep_trans; [exact R1|].
  assert (HU : Forall (fun d => (d <= 1)%nat) (hdd hb :: dg u)).
  { constructor; [apply hdd_le1|]. apply lin3e9_unit.dg_le1. exact Hu. }
  pose proof (lin3e17_cls.cit_run l (n + 3)%N (g - 4)%N (hdd hb :: dg u) rr ltac:(lia) ltac:(lia) HU) as R2.
  replace (3 + N.to_nat n)%nat with (N.to_nat (n + 3)%N) by lia.
  replace (n + 9)%N with (n + 3 + 6)%N by lia.
  eapply evstep_trans; [exact R2|].
  destruct (okG_blk _ Hok) as (_ & _ & Hb). rewrite wE_length in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb.
  fold itLd. rewrite (wE_dg hb u Hu). apply evstep_refl.
Qed.
End lin3e17_ddj.

Module lin3e17_law.
Import lin3r_rules lin3b1_jump lin3s7_blk lin3e9_unit lin3e17_abs lin3e17_val.
Local Open Scope N_scope.
Fixpoint cK (p : nat) : Z :=
  match p with O => 0%Z | S p' => (4 ^ Z.of_nat p' * (24 * Z.of_N (LpN (S p')) - 16) + cK p')%Z end.
Fixpoint qK (p : nat) : N := match p with O => 0 | S p' => 6 * LpN (S p') + qK p' end.
Lemma LpN_Z p : (3 * Z.of_N (LpN p) = 4 ^ Z.of_nat (S p) - 1)%Z.
Proof. pose proof (pow4_Lp p) as E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow, nat_N_Z in E. lia. Qed.
Lemma cK_closed p : (15 * cK p = 8 * 16 ^ Z.of_nat (S p) - 30 * 4 ^ Z.of_nat (S p) - 8)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [cK]. pose proof (LpN_Z (S p)) as EL.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in * by lia.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (b := (16 ^ Z.of_nat p)%Z) in *.
  assert (Eab : (b = a * a)%Z).
  { unfold a, b. change 16%Z with (4 * 4)%Z. rewrite Z.pow_mul_l. reflexivity. }
  nia.
Qed.
Lemma pow4S k : (4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k)%Z.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma qK_closed p : (3 * Z.of_N (qK p) = 2 * 4 ^ Z.of_nat (S (S p)) - 32 - 6 * Z.of_nat p)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [qK]. pose proof (LpN_Z (S p)) as EL.
  rewrite N2Z.inj_add, N2Z.inj_mul. rewrite (pow4S (S (S p))). rewrite Nat2Z.inj_succ. change (Z.of_N 6) with 6%Z. lia.
Qed.
Lemma absT_dts p : forall T, absT T (6 * LpN p - 4) (dtsN p) = (4 ^ Z.of_nat p * T - cK p)%Z.
Proof.
  induction p as [|p IH]; intro T; [cbn [dtsN absT cK Z.of_nat]; rewrite Z.pow_0_r; lia|].
  cbn [dtsN absT cK]. rewrite lin3e0_fastphi.LpF_eq, IH.
  pose proof (LpN_pos (S p)). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  replace (Z.of_N (6 * LpN (S p) - 4 - 2)) with (6 * Z.of_N (LpN (S p)) - 6)%Z by lia. ring.
Qed.
Lemma absQ_dts p : absQ (6 * LpN p - 4) (dtsN p) = qK p.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [dtsN absQ qK]. rewrite lin3e0_fastphi.LpF_eq, IH.
  pose proof (LpN_pos (S p)). lia.
Qed.
Fixpoint absG (G : N) (hs : list N) : N := match hs with [] => G | h :: hs' => absG (h - 4) hs' end.
End lin3e17_law.

Module lin3e17_bval.
Import lin3k_phi lin3b1_jump lin3r20_round lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_ddj lin3e17_law.
Theorem Ev_wE hb u : NF u ->
  (Ev (wEof hb u) + 32 * Ev (u ++ [pB; pDp; pB]) =
   2048 * 4 ^ Z.of_nat (S (length u)) * (Z.of_nat (hdd hb) + 1) + 12)%Z.
Proof.
  intro Hu. unfold wEof. rewrite (Ev_app u _ Hu), (Ev_app (shp (hdd hb) u) _ (shp_NF u (hdd hb))).
  pose proof (Tv_shp u (hdd hb) (hdd_le1 hb) Hu) as ET. apply (f_equal Z.of_N) in ET.
  rewrite !N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, !nat_N_Z in ET.
  pose proof (lastlo_le u (hdd hb) (hdd_le1 hb) Hu) as Hl.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (E1 : Ev [pB; pDp; pB] = 120%Z) by reflexivity.
  rewrite E1. cbn [length].
  change (4 ^ Z.of_nat 3)%Z with 64%Z. change (4 ^ Z.of_nat 6)%Z with 4096%Z.
  change (Z.of_N 4) with 4%Z in ET. change (Z.of_N 2) with 2%Z in ET. change (Z.of_N 1) with 1%Z in ET.
  destruct (lastlo (hdd hb) u) as [|[|k]]; [| |lia].
  - assert (E2 : Ev [mkp 0 0; pD; pC; pD; pC; pDp] = 4364%Z) by reflexivity. rewrite E2.
    change (Z.of_nat 0) with 0%Z in ET. lia.
  - assert (E2 : Ev [mkp 1 0; pD; pC; pD; pC; pDp] = 12556%Z) by reflexivity. rewrite E2.
    change (Z.of_nat 1) with 1%Z in ET. lia.
Qed.
Lemma cells_wE hb u : NF u -> (cellsW (wEof hb u) + 2 = cellsW (u ++ [pB; pDp; pB]) + N.of_nat (hdd hb))%N.
Proof.
  intro Hu. pose proof (wE_dg hb u Hu) as E. apply (f_equal dsum) in E.
  rewrite !dsum_app in E. cbn [dsum itLd] in E.
  pose proof (dsum_dg (wEof hb u)) as D1. pose proof (dsum_dg u) as D2.
  rewrite cellsW_app'. cbn [cellsW ccl]. lia.
Qed.
Definition CB (q : nat) (h : nat) : Z :=
  (32 * cK (q - 1) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat h + 1) + Z.of_N (qK (q - 1)) + Z.of_nat h
   + 2 * Z.of_nat q + 26)%Z.
End lin3e17_bval.
