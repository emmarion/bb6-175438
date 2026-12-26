From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3w_episodes lin3w_wipe.
From L3 Require Import lin3e16_turn lin3e35_wok lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e35_size lin3e33_trunc lin3e94_reg lin3e94_trunc lin3e94_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3d31_child lin3e35_kap lin3e35_cst lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e21_res lin3e77_end lin3e9_inv lin3e77_real lin3e96_ind lin3e50_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem trs_chr_any ka a n Gx objs R l cf : (3 <= ka)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  TrS ka a n Gx objs R l cf ->
  exists (X0 : N) Ktop r0, (2 <= X0)%N /\
    30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                             (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (a - 2))) /\
    cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(N.to_nat (X0 - 2)) *>
      trailR (map (fun r => (fB (P0K ka) r - 2)%N) (rzT ka i n))
             ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den (runsT (PK ka) objs R) 0inf).
Proof.
  intros Hk i HI. unfold TrS, InvS in HI. fold i in HI.
  destruct HI as (X0 & HS & HX0 & Hne & (_ & HRg & _) & _ & EL30).
  assert (HXs : Forall (fun X => (2 <= X)%N) (map (fB (P0K ka)) (rzT ka i n))).
  { apply Forall_forall. intros X HX. apply in_map_iff in HX as (r & <- & Hr).
    rewrite Forall_forall in HRg.
    pose proof (fB_big (P0K ka) (hK ka) (clK ka) (hl_K ka Hk) (crK ka) (res_K ka Hk) ltac:(pose proof (P0_ge ka Hk); lia) r (HRg r Hr)) as [H _]. lia. }
  destruct (walk_chr _ _ _ _ _ _ _ HX0 HXs HS) as (Ktop & r0 & E & HK & HZ).
  exists X0, Ktop, r0. split; [exact HX0|]. split; [exact EL30|]. split; [exact E|]. split; [exact HK|].
  rewrite HZ, map_map. reflexivity.
Qed.
Theorem end2_gen PE wJ s K' cnt st c l Ktop W0 r0 Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  stk (dg wJ) = s :: K' -> specSt PE wJ cnt = Some (st, c) ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat c) *> Z ->
  lin3w_wipe.CHr (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])%nat) Ktop W0 r0 -[tm]->* rden st l Z.
Proof.
  intros HK HW Hs HS HZ.
  rewrite app_assoc, (spec_toks s K' (dg wJ) Hs).
  pose proof (toks_walk l (N.to_nat cnt) (1 :: dg wJ ++ [0; 0])%nat Ktop W0 r0 HK HW ltac:(discriminate)) as R4.
  cbn [inc_head] in R4. rewrite HZ in R4.
  eapply evstep_trans; [exact R4|]. exact (specSt_ok PE wJ cnt st c l Z HS).
Qed.
Theorem end2_odd m0 l Fb0 st cs Ktop W0 r0 Z :
  specO m0 l Fb0 = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LOd m0 l Fb0) Ktop W0 r0 -[tm]->* rden st (LbotO l) Z.
Proof.
  intros HS HK HW HZ. unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotO l) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LOd, LO, firstToks. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Theorem end2_even l Fb st cs Ktop W0 r0 Z :
  specE l Fb = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LE l Fb) Ktop W0 r0 -[tm]->* rden st (LbotE l Fb) Z.
Proof.
  intros HS HK HW HZ. unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotE l Fb) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LE, toksF. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Definition LbotL (m : nat) (Fb1 : N) : side := if Nat.even m then LbotO (seqL m) else LbotE (seqL m) (FbStop m Fb1).
