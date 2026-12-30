(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb
 d27_to_d36_late e0_to_e0_fastphi e12_to_e12_place e1b_to_e1b_sim8 m3_to_s6_dd r2_to_r6_sym r3_junc_to_junc r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d42_bend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death.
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
  destruct (life_drop t1 (S p) l0 n G r (or_intror eq_refl) ltac:(lia) HG) as (G2 & EG & Hdrop).
  rewrite lin3d26_debris.shed_base_ls in Hdrop. exists G2. split; assumption.
Qed.
End lin3d42_bend.

Module lin3m3_beven.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d27_death lin3d42_bend
 lin3d44_partial lin3s2_train.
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

Module lin3s10_core.
Import lin3t_round lin3k_phi lin3b1_jump.
Definition WOvC (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvC_eq Pb : WOvC Pb = lin3m3_ovf.WOvN Pb.
Proof. unfold WOvC, lin3m3_ovf.WOvN. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
End lin3s10_core.

Module lin3s13_konst.
Import lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Definition SW13 (p : nat) : nat :=
  match lin3s9_fresh.findp 64 1 p with
  | Some p0 => (p - p0) + dsum (dg (blkN p0 (LpN p0 - (1 + N.of_nat (p - p0)))))
  | None => lin3d25_window.SWN p
  end.
Lemma dsum_dgA j : dsum (dg (repeat pA j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. lia. Qed.
Theorem SW13_eq p : SW13 p = lin3d25_window.SWN p.
Proof.
  unfold SW13. destruct (lin3s9_fresh.findp 64 1 p) as [p0|] eqn:Hp; [|reflexivity].
  destruct (lin3s9_fresh.findp_spec 64 1 p p0 Hp) as (H1 & H2 & HL).
  unfold lin3d25_window.SWN. rewrite blkFast_eq.
  pose proof (lin3s9_fresh.blk_top (p - p0) p0 1 ltac:(lia)) as E.
  replace (p - p0 + p0) with p in E by lia. rewrite E, dg_app, lin3d14_kappa.dsum_app, dsum_dgA.
  replace (1 + N.of_nat (p - p0))%N with (N.of_nat (p - p0) + 1)%N by lia. reflexivity.
Qed.
Local Open Scope Z_scope.
Definition TN13 := lin3d25_window.threshold SW13.
Lemma TN13_eq P : TN13 P = lin3d25_window.TN P.
Proof. unfold TN13, lin3d25_window.TN, lin3d25_window.threshold. rewrite SW13_eq. reflexivity. Qed.
Definition cAN13 P := 3 * TN13 P + 2.
Lemma cAN13_eq P : cAN13 P = lin3d39_inst.cAN P.
Proof. unfold cAN13. rewrite TN13_eq. reflexivity. Qed.
Definition KturnF13 := lin3m2_rcfg.turn_cost TN13.
Lemma KturnF13_eq p : KturnF13 p = lin3m2_rcfg.KturnF p.
Proof. unfold KturnF13, lin3m2_rcfg.turn_cost. rewrite !TN13_eq. reflexivity. Qed.
Definition KdF13 := lin3m2_rcfg.death_cost SW13.
Lemma KdF13_eq q : KdF13 q = lin3m2_rcfg.KdF q.
Proof. apply lin3m2_rcfg.death_cost_eq, SW13_eq. Qed.
End lin3s13_konst.

Module lin3s4_sweep3.
Import lin3r_rules lin3b2_rle lin3b2_sim.
Ltac st1 := eapply multistep_S; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
(* After the first 0111, every further triple of ones writes 011
   on the left. Keep that left side directly in run form. *)
Fixpoint addTriples (n : nat) L :=
  match n with O => L | S m => addTriples m ((S0,1%N)::(S1,2%N)::L) end.
Lemma triples n : forall L l r,
  den L l {{B}}> [1]^^(3*n) *> r -[tm]->> (3*n) / den (addTriples n L) l {{B}}> r.
Proof.
  induction n as [|n IH]; intros L l r; [apply multistep_0|].
  replace (3 * S n) with (3 + 3*n) by lia. cbn [addTriples].
  do 3 st1. exact (IH ((S0,1%N)::(S1,2%N)::L) l r).
Qed.
Definition blockOut m L := addTriples m ((S0,1%N)::(S1,3%N)::L).
Lemma block3 m L l r :
  den L l {{B}}> [0] *> [1]^^(3*S m) *> r -[tm]->> (6 + 3*m) / den (blockOut m L) l {{B}}> r.
Proof.
  replace (3 * S m) with (3 + 3*m) by lia. unfold blockOut. do 6 st1. exact (triples m ((S0,1%N)::(S1,3%N)::L) l r).
Qed.
Fixpoint sweepRuns (L R : list run) {struct R} : option (list run * N * list run * N) :=
  match R with
  | (S1,a)::(S0,g)::R' =>
    if (0 <? a)%N && (a mod 3 =? 0)%N && (0 <? g)%N then
      let L' := blockOut (N.to_nat (a/3-1)) L in
      let k := (a+3)%N in
      let stop := Some (L',g,R',k) in
      if (g =? 1)%N then
        match sweepRuns L' R' with
        | Some (L2,g2,R2,k2) => Some (L2,g2,R2,(k+k2)%N)
        | None => stop
        end
      else stop
    else None
  | _ => None
  end.
Lemma sweepRuns_ok : forall L R LL g RR k, sweepRuns L R = Some (LL,g,RR,k) ->
  (0 < g)%N /\ forall l r,
  den L l {{B}}> [0] *> den R r -[tm]->> (N.to_nat k) / den LL l {{B}}> [0]^^(N.to_nat g) *> den RR r.
Proof.
  fix IH 2. intros L [|[[] a] [|[[] b] R]] LL g RR k H; cbn [sweepRuns] in H; try discriminate.
  destruct (_ && _)%bool eqn:F; [|discriminate].
  apply andb_prop in F as [F Hb]. apply andb_prop in F as [Ha E].
  apply N.ltb_lt in Ha, Hb. apply N.eqb_eq in E.
  set (m := N.to_nat (a/3-1)) in *.
  assert (A : N.to_nat a = 3*S m) by (unfold m; pose proof (N.div_mod a 3 ltac:(lia)); lia).
  assert (Step : forall l r,
    den L l {{B}}> [0] *> den ((S1,a)::(S0,b)::R) r -[tm]->> (N.to_nat (a+3)) /
       den (blockOut m L) l {{B}}> [0]^^(N.to_nat b) *> den R r).
  { intros l r. cbn [den]. rewrite A. replace (N.to_nat (a+3)) with (6+3*m) by lia. apply block3. }
  destruct (N.eqb_spec b 1) as [->|]; [|injection H as <- <- <- <-; auto].
  destruct (sweepRuns (blockOut m L) R) as [[[[L2 b2] R2] t]|] eqn:E2;
    [|injection H as <- <- <- <-; auto].
  injection H as <- <- <- <-. destruct (IH _ _ _ _ _ _ E2) as [G Run].
  split; [exact G|]. intros l r. rewrite N2Nat.inj_add.
  eapply multistep_trans; [apply Step|apply Run].
Qed.
End lin3s4_sweep3.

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
  destruct (climbChk P ((Z.of_N G - UoN P) + lin3d39_inst.c1N P) [Z.of_N H0] (0%nat, [])) as [[[Pt ft] ot]|] eqn:EK;
    [|discriminate].
  destruct (Z.leb _ _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EC as <- <-.
  apply andb_prop in Eb as [Eb Hh]. apply andb_prop in Eb as [Hc Hev].
  apply Z.leb_le in Hc. apply Z.leb_le in Hh.
  rewrite <- lin3d39_inst.c1N_eq in EK by exact HP.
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

Module lin3e25_sim.
Import lin3r_rules lin3d25_train lin3b2_rle.
Fixpoint trN (gs : list N) (Y : list run) : list run :=
  match gs with [] => Y | g :: gs' => (S1, 6%N) :: (S0, g) :: trN gs' Y end.
Lemma trN_den gs : forall Y r, den (trN gs Y) r = trainR (map N.to_nat gs) (den Y r).
Proof. induction gs as [|g gs IH]; intros Y r; [reflexivity|]. cbn [trN den map trainR]. rewrite IH. reflexivity. Qed.
Definition hcN (q : nat) : list N := map Z.to_N (lin3d32_climb.hcZ q).
Lemma hcN_eq q : map N.to_nat (hcN q) = lin3d32_climb.hc q.
Proof.
  unfold hcN. rewrite <- lin3d32_climb.hcZ_eq, !map_map.
  rewrite <- (map_id (lin3d32_climb.hc q)) at 2. apply map_ext. intro a. lia.
Qed.
Definition DdR : list run := [(S1, 12%N); (S0, 1%N); (S1, 2%N)].
Lemma DdR_den Y r : den (DdR ++ Y) r = lin3d28_dd.Dd *> den Y r.
Proof. reflexivity. Qed.
End lin3e25_sim.

Module lin3e57_fun.
Import lin3r_round lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3b2_rle lin3e25_sim.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Lemma Uo_eq P : lin3s9_uo.UoQ P = Uout P.
Proof. rewrite lin3s9_uo.UoQ_eq. apply lin3d25_window.UoN_eq. Qed.
Lemma Kt_eq P : KO.KturnF13 P = Kturn P.
Proof. rewrite KO.KturnF13_eq. apply lin3m2_rcfg.KturnF_eq. Qed.
Local Close Scope Z_scope.
Local Open Scope N_scope.
Lemma far_den p Fb X :
  den (trN (hcN p) (DdR ++ (S0, Fb) :: X)) 0inf = trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> den X 0inf).
Proof. rewrite trN_den, hcN_eq, DdR_den. reflexivity. Qed.
Lemma ls_two l (a b : nat) K T : ls l ((a :: b :: K) ++ T) = ls (ls l (K ++ T)) [a; b].
Proof. exact (ls_app' l [a; b] (K ++ T)). Qed.
Local Open Scope Z_scope.
End lin3e57_fun.

Module lin3d27_orbit.
Import lin3t_round lin3k_phi lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris.
Local Open Scope nat_scope.
Lemma HyB_const n : 1 <= n -> (0 <= z1k n - Kturn (pk n - 1) + Uout (pk n - 1))%Z.
Proof.
  intro Hn. pose proof (pk_ge n) as Hpk. set (p := pk n - 1).
  assert (Hp : 1 <= p) by (unfold p; lia).
  pose proof (Ul_top p Hp) as U.
  destruct (UO_step p t1 (2 * Lp p - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos p); lia)) as (c & E & Hc & _).
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in E by lia.
  assert (Hz : (4 <= z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  unfold Kturn, Uout. destruct Hc as [-> | ->]; lia.
Qed.
End lin3d27_orbit.

Module lin3e65_tail.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris
 lin3d44_partial lin3m1_shed lin3d26_hand lin3d27_levels lin3d27_orbit lin3e57_fun.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Definition tokB3 (s n : N) : nat := 6 + (3 * N.to_nat s + N.to_nat n).
Definition tokB1 (m : nat) : nat := 3 + mS (2 * Lp (pk (S m)) - 2 - wk m) 2.
Definition gapB (m : nat) : Z := Uout (pk (S m) - 1) + z1k (S m) - Kturn (pk (S m) - 1).
Theorem tailB_run m s nn a H l0 r : LateComp (S m) -> (N.to_nat s <= 2 * Lp (pk (S m)))%nat ->
  Z.of_N a = UO (pk (S m)) t1 (N.to_nat s) + (10 - 58 * Z.of_nat (Lp m)) ->
  Z.of_N H = 2 ^ muZ (pk (S m)) + 1200 * Z.of_nat (Lp m) + 676 ->
  cfgR l0 (N.to_nat nn) (enc (phiO (pk (S m)) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat a) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls (ls l0 [2%nat; tokB3 s nn]) [2%nat; tokB1 m]) 2 (enc (phiO (pk (S m) - 1) (fresh (pk (S m) - 1))))
       (tc t1 *> [S0]^^(Z.to_nat (gapB m)) *> r).
Proof.
  intros HLC Hs Ha HH. set (n := S m) in *. set (P := pk n) in *.
  destruct (level_closed m) as (_ & _ & _ & _ & HB & H0 & _). cbv zeta in HB, H0. fold n in HB, H0.
  pose proof (cA_closed m) as HcA. fold n in HcA. fold P in HcA.
  pose proof (pk_ge n) as Hpk. fold P in Hpk.
  destruct (late_entry_level n ltac:(unfold n; lia) HLC (N.to_nat s) l0 (N.to_nat nn) (N.to_nat H) r Hs
              ltac:(fold P; rewrite HB; lia) ltac:(fold P; rewrite H0, HcA; lia)) as (G & h & HG & Hh & R1).
  fold P in HG, Hh, R1. rewrite HB in HG.
  assert (EG : G = N.to_nat a) by lia. subst G.
  replace (n - 1)%nat with m in Hh, R1 by (unfold n; lia).
  rewrite lin3d26_debris.shed_base_ls in R1.
  pose proof (HyB_const n ltac:(unfold n; lia)) as Hy. fold P in Hy.
  assert (ESP : S (P - 1) = P) by lia.
  pose proof (wk_room n ltac:(unfold n; lia)) as Hwr. fold P in Hwr.
  replace (n - 1)%nat with m in Hwr by (unfold n; lia).
  pose proof (shed_x (P - 1) (2 * Lp P - 2 - wk m) (z1k n) h (Z.to_nat (gapB m))
                (ls l0 [2%nat; (3 + (3 + (3 * N.to_nat s + N.to_nat nn)))%nat]) 2 r ltac:(lia)
                ltac:(rewrite ESP; lia) ltac:(rewrite ESP; lia) ltac:(unfold gapB; fold n; fold P; lia)) as R2.
  rewrite ESP in R2.
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma gapB_val m : (lin3s9_uo.UoQ (pk (S m) - 1) - KO.KturnF13 (pk (S m) - 1) =? -4) = true ->
  gapB m = 834 + 1382 * Z.of_nat (Lp m).
Proof.
  intro H. apply Z.eqb_eq in H. rewrite Uo_eq, Kt_eq in H.
  destruct (level_closed m) as (_ & _ & _ & _ & _ & _ & H1 & _). cbv zeta in H1.
  unfold gapB. rewrite H1. lia.
Qed.
End lin3e65_tail.
