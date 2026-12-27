(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d20_to_d39_inst d28_to_d44_partial d40_to_r20_jumpc
 m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d42_bend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d14_kappa lin3d18_frame lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death.
Local Open Scope nat_scope.
Lemma dstk_app42 A B : dstk (A ++ B) = dstk B ++ dstk A.
Proof.
  induction A as [|a A IH]; cbn [app dstk]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.
Definition mshedB (P n : nat) : nat := 3 + (3 * (2 * Lp P - 2) + n).
Lemma life_shed p l0 n G r : 1 <= p ->
  (0 <= Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z ->
  exists G2, Z.of_nat G2 = (Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z /\
    cfgR l0 n (enc (phiO (S (S p)) (2 * Lp (S (S p)) - 2))) (tc t1 *> [S0]^^G *> r) -[tm]->+
    cfgR (ls l0 (dstk [mshedB (S (S p)) n])) 2 (enc (phiO (S p) (2 * Lp (S p) - 2))) (tc t1 *> [S0]^^G2 *> r).
Proof.
  intros Hp HG.
  assert (HKt : (0 <= Uout (S p) <= Kturn (S p))%Z).
  { pose proof (lin3d26_debris.Ul_top (S p) ltac:(lia)) as U.
    destruct (UO_step (S p) t1 (2 * Lp (S p) - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos (S p)); lia))
      as (c & E & _ & _).
    replace (2 * Lp (S p) - 1 - 1) with (2 * Lp (S p) - 2) in E by lia.
    pose proof (UO_nonneg (S p) t1 (2 * Lp (S p) - 2) (or_intror eq_refl) ltac:(lia)).
    unfold Uout, Kturn. lia. }
  destruct (shed_margin (S p) t1 0 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_intror eq_refl) ltac:(lia))
    as (c & _ & Hc0).
  set (G2 := G - Z.to_nat (Uout (S (S p))) - c).
  destruct (shed_margin (S p) t1 G2 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_intror eq_refl) ltac:(lia))
    as (c' & Hsh & Hc).
  assert (Ecc : c' = c) by (unfold UO in *; lia). subst c'.
  assert (HcK : (Z.of_nat c = Kturn (S p) - Uout (S p))%Z)
    by (unfold Uout, UO, Kturn, muZ in *; lia).
  assert (HUo : (0 <= Uout (S (S p)))%Z) by (apply UO_nonneg; [right; reflexivity | lia]).
  destruct (life_out (S (S p)) l0 n (c + G2) r ltac:(lia)) as (u & Hu & Hlife).
  assert (EG : u + (c + G2) = G) by (unfold G2; lia). rewrite EG in Hlife.
  exists G2. split; [unfold G2; lia|].
  rewrite lin3d26_debris.shed_base_ls in Hsh. cbn [dstk app]. unfold mshedB.
  eapply evstep_progress_trans; [exact Hlife | exact Hsh].
Qed.
End lin3d42_bend.

Module lin3m3_beven.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d27_death
 lin3d42_bend lin3d44_partial lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s2_train.
Theorem beven_end p l0 n G H' R : (1 <= p)%nat ->
  (0 <= Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z ->
  TrainOK (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) [H'] ->
  (Kd (S p) <= stepm (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) H')%Z ->
  cfgR l0 n (enc (phiO (S (S p)) (2 * Lp (S (S p)) - 2))) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H' *> R) -[tm]->+
  l0 {{C}}> [S1;S0] *> rs (repeat Tp (S (mshedB (S (S p)) n)))
    ([S0] *> trainR (map S (mmem (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) :: Mdeath (S p) 2))
       (mk6 *> rs (tl0 (repeat Tp 7))
          (Ddeath *> [S0]^^(Z.to_nat (stepm (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) H' - Kd (S p))) *> R))).
Proof.
  intros Hp Hroom HT HKd.
  set (e' := (Z.of_nat G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  destruct (life_shed p l0 n G (mk6 *> [S0]^^H' *> R) Hp Hroom) as (G2 & HG2 & R3).
  assert (EG2 : G2 = Z.to_nat (Uout (S p) + e')) by (unfold e'; lia). subst G2.
  destruct HT as (Hc & Hev & Hh & _).
  pose proof (lin3s2_train.comp1 (S p) (ls l0 (dstk [mshedB (S (S p)) n])) e' H' R ltac:(lia) Hc Hev
                ltac:(unfold e' in *; lia) Hh) as R4.
  change [2; 3 + mmem (S p) e'] with (dstk [mmem (S p) e']) in R4.
  rewrite <- ls_app', <- dstk_app42 in R4. cbn [app] in R4.
  set (h' := Z.to_nat (Uout (S p) + stepm (S p) e' H')) in R4.
  pose proof (lin3m1_shed.death_walk (S p) l0 [] [] [mshedB (S (S p)) n; mmem (S p) e'] 2 h' R ltac:(lia)
                (Forall_nil _) ltac:(unfold h'; lia)) as R5.
  cbn [app ls] in R5. unfold fresh in R5.
  replace (Z.to_nat (Z.of_nat h' - Uout (S p) - Kd (S p))) with (Z.to_nat (stepm (S p) e' H' - Kd (S p))) in R5
    by (unfold h'; f_equal; lia).
  unfold lin3m1_shed.wlist in R5. cbn [app hd tl] in R5.
  eapply progress_trans; [exact R3|]. eapply progress_trans; [exact R4|]. exact R5.
Qed.
Definition mmemZ (P : nat) (e : Z) : Z := (pw2 P - lin3d39_inst.cAN P - 3 * e - 1)%Z.
Lemma mmemZ_eq P e : (1 <= P)%nat -> Z.to_nat (mmemZ P e) = mmem P e.
Proof. intro HP. unfold mmemZ, mmem. rewrite pw2_eq, <- (lin3d39_inst.cAN_eq P HP). reflexivity. Qed.
Definition bevenChk (P : nat) (G H' : N) : option (Z * Z) :=
  let p1 := (P - 1)%nat in
  let e' := (Z.of_N G - UoN P - lin3m2_rcfg.KturnF p1)%Z in
  let st := stepZ (UoN p1) (lin3d39_inst.cAN p1) (pw2 p1) e' H' in
  if (Nat.leb 3 P && Z.leb 0 (e' + UoN p1) && Z.leb e' (- TN p1) && Z.even e' && Z.leb 0 (st + UoN p1) &&
      Z.leb (lin3m2_rcfg.KdF p1) st)%bool
  then Some (e', st) else None.
End lin3m3_beven.

Module lin3e55_reent.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d27_death lin3d28_climb lin3d32_rho
 lin3d32_climb lin3d42_bend lin3d44_partial lin3m2_reent lin3s2_train lin3m3_reent lin3m3_beven.
Theorem reent_run P G H0 H1 e st l0 r : (1 <= P)%nat -> reentChk P G H0 H1 = Some (e, st) ->
  e = (Z.of_N G - Uout P)%Z /\
  st = stepm (S P) (cstep P e (N.to_nat H0)) (N.to_nat H1) /\
  (0 <= Uout (S P) + st)%Z /\
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(N.to_nat G) *> trainR [N.to_nat H0; N.to_nat H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e (N.to_nat H0)]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + st)) *> r).
Proof.
  intros HP EC. unfold reentChk in EC.
  destruct (climbChk P ((Z.of_N G - UoN P) + lin3m2_rcfg.c1F P) [Z.of_N H0] (0%nat, [])) as [[[Pt ft] ot]|] eqn:EK;
    [|discriminate].
  destruct (Z.leb _ _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EC as <- <-.
  apply andb_prop in Eb as [Eb Hh]. apply andb_prop in Eb as [Hc Hev].
  apply Z.leb_le in Hc. apply Z.leb_le in Hh.
  rewrite lin3m2_rcfg.c1F_eq in EK by exact HP.
  rewrite !UoN_eq in *. rewrite TN_eq in Hc. rewrite <- (lin3d39_inst.cAN_eq (S P) ltac:(lia)), pw2_eq in Hh |- *.
  set (e := (Z.of_N G - Uout P)%Z) in *.
  assert (EK' : climbChk P (e + c1 P) (map Z.of_nat [N.to_nat H0]) (0%nat, []) = Some (Pt, ft, ot))
    by (cbn [map]; rewrite N_nat_Z; exact EK).
  destruct (climbChk_sound [N.to_nat H0] P e (0%nat, []) Pt ft ot HP EK') as (HC & _ & _).
  rewrite cstepN_eq in Hc, Hev, Hh |- * by exact HP.
  set (e1 := cstep P e (N.to_nat H0)) in *.
  assert (Est : stepZ (Uout (S P)) (cA (S P)) (2 ^ muZ (S P)) e1 H1 = stepm (S P) e1 (N.to_nat H1)).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in Hh |- *.
  assert (HT : TrainOK (S P) e1 [N.to_nat H1]) by (cbn [TrainOK]; repeat split; try assumption; lia).
  pose proof (reent_step_x P e (N.to_nat H0) (N.to_nat H1) l0 r HP ltac:(unfold e; lia) HC HT) as R.
  fold e1 in R.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  replace (N.to_nat G) with (Z.to_nat (Uout P + e)) by (unfold e; lia).
  exact R.
Qed.
Theorem beven_run P G H' e' st l0 n R : bevenChk P G H' = Some (e', st) ->
  exists p, P = S (S p) /\ (1 <= p)%nat /\ e' = (Z.of_N G - Uout P - Kturn (S p))%Z /\
    st = stepm (S p) e' (N.to_nat H') /\ (Kd (S p) <= st)%Z /\
    cfgR l0 n (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H') *> R) -[tm]->+
    l0 {{C}}> [S1;S0] *> rs (repeat Tp (S (mshedB P n)))
      ([S0] *> trainR (map S (mmem (S p) e' :: Mdeath (S p) 2))
         (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (st - Kd (S p))) *> R))).
Proof.
  intro EB. unfold bevenChk in EB.
  destruct (Nat.leb 3 P && _ && _ && _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EB as <- <-.
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with
  | H1 : Nat.leb 3 P = true, H2 : Z.leb 0 _ = true, H3 : Z.leb _ (- _) = true, H4 : Z.even _ = true,
    H5 : Z.leb 0 (_ + _) = true, H6 : Z.leb (lin3m2_rcfg.KdF _) _ = true |- _ =>
      apply Nat.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H5;
      apply Z.leb_le in H6; rename H1 into H3P, H2 into Hroom, H3 into Hc, H4 into Hev, H5 into Hh, H6 into HKd
  end.
  destruct (ex_intro (fun p => P = S (S p)) (P - 2)%nat ltac:(lia)) as [p EP]. subst P.
  replace (S (S p) - 1)%nat with (S p) in * by lia.
  rewrite lin3m2_rcfg.KturnF_eq, !UoN_eq, TN_eq, lin3m2_rcfg.KdF_eq, <- (lin3d39_inst.cAN_eq (S p) ltac:(lia)),
    pw2_eq in *.
  set (e := (Z.of_N G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  assert (Est : stepZ (Uout (S p)) (cA (S p)) (2 ^ muZ (S p)) e H' = stepm (S p) e (N.to_nat H')).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in *.
  pose proof (beven_end p l0 n (N.to_nat G) (N.to_nat H') R ltac:(lia) ltac:(unfold e in Hroom; lia)) as R1.
  rewrite N_nat_Z in R1. fold e in R1.
  specialize (R1 ltac:(cbn [TrainOK]; repeat split; try assumption; lia) HKd).
  exists p. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HKd|].
  exact R1.
Qed.
End lin3e55_reent.
