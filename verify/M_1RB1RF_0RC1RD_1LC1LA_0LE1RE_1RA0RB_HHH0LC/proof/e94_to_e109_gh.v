(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e21_to_e196_balance e33_to_e108_tow e35_to_e702_origin
 e77_to_e98_inst e83_to_e105_model e89_to_e701_range r_to_t_count.
From L3 Require lin3e94_trunc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e94_end.
Import lin3e16_turn lin3e21_res lin3r_round lin3b2_rle lin3e35_kap lin3e35_hcr lin3e36_res lin3e36_resK lin3e13_turn lin3e9_inv lin3e83_law lin3e35_cst lin3e35_wok lin3e20_asc
 lin3e26_step Znumtheory Zpow_facts lin3e35_size lin3e92_inv lin3e33_trunc lin3e94_reg lin3e94_trunc.
Local Open Scope Z_scope.
Lemma walk_chr P0 l X0 Xs Gx R cf : (2 <= X0)%N -> Forall (fun X => (2 <= X)%N) Xs ->
  St26 P0 l X0 Xs Gx None None [] R cf ->
  exists Ktop r0, cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Proof.
  intros HX0 HXs (Bs2 & a & Rr & HB & Ha & -> & EG).
  exists (btoks (Bs2 ++ rev (X0 :: Xs))), ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf).
  assert (HF : Forall (fun X => (2 <= X)%N) (X0 :: Xs)) by (constructor; assumption).
  split; [|split].
  - unfold Walk, lin3w_wipe.CHr. cbn [rs rc].
    replace (N.to_nat a) with (S (S (N.to_nat (a - 2)))) by lia. reflexivity.
  - apply btoks_ge2. apply Forall_app. split; [exact HB|apply Forall_rev; exact HF].
  - unfold btoks. rewrite flat_map_app. fold (btoks Bs2). fold (btoks (rev (X0 :: Xs))).
    rewrite (e13_trail (btoks Bs2) X0 Xs [Tp] _ (btoks_ge2 _ HB) eq_refl HF).
    rewrite (walk_blocks Bs2 [Tp] _ eq_refl HB). cbn [tl0 rs]. rewrite EG. reflexivity.
Qed.
Theorem trs_chr_any ka a n Gx R l cf : (3 <= ka)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  TrS ka a n Gx R l cf ->
  exists (X0 : N) Ktop r0, (2 <= X0)%N /\
    30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                             (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (a - 2))) /\
    cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(N.to_nat (X0 - 2)) *>
      trailR (map (fun r => (fB (P0K ka) r - 2)%N) (rzT ka i n))
             ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Proof.
  intros Hk i HI. unfold TrS in HI. fold i in HI.
  destruct HI as (X0 & HS & HX0 & Hne & (_ & HRg & _) & _ & EL30).
  assert (HXs : Forall (fun X => (2 <= X)%N) (map (fB (P0K ka)) (rzT ka i n))).
  { apply Forall_forall. intros X HX. apply in_map_iff in HX as (r & <- & Hr).
    rewrite Forall_forall in HRg.
    pose proof (fB_big (P0K ka) (hK ka) (clK ka) (hl_K ka Hk) (crK ka) (res_K ka Hk) ltac:(pose proof (P0_ge ka Hk); lia) r (HRg r Hr)) as [H _]. lia. }
  destruct (walk_chr _ _ _ _ _ _ _ HX0 HXs HS) as (Ktop & r0 & E & HK & HZ).
  exists X0, Ktop, r0. split; [exact HX0|]. split; [exact EL30|]. split; [exact E|]. split; [exact HK|].
  rewrite HZ, map_map. reflexivity.
Qed.
Section E.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0v := (P0K ka).
Theorem trs_chr n Gx R l cf : (4 <= nn)%nat ->
  let i := (i0K ka + (nn - 2))%nat in
  TrS ka nn n Gx R l cf ->
  exists Ktop r0, cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(Z.to_nat (tok1 ka i - 2)) *>
      trailR (map (fun r => (fB P0v r - 2)%N) (rzT ka i n))
             ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Proof.
  intros Hn i HI.
  destruct (trs_chr_any ka nn n Gx R l cf Hk HI) as (X0 & top & r0 & HX0 & EL30 & E & HK & HZ).
  pose proof (L30_tok ka nn Hk Hfit (nn - 2) ltac:(lia)) as L. fold i in L, HZ.
  exists top, r0. split; [exact E|]. split; [exact HK|].
  rewrite HZ. replace (N.to_nat (X0 - 2)) with (Z.to_nat (tok1 ka i - 2)) by lia. reflexivity.
Qed.
End E.
End lin3e94_end.

Module lin3e109_gh.
Import lin3e16_turn lin3e21_res lin3r_round lin3t_round lin3b2_rle lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e26_step Znumtheory Zpow_facts
 lin3e92_inv lin3e33_trunc lin3e94_trunc lin3e94_end lin3e9_inv lin3c3_marker lin3e109_cst.
Local Open Scope Z_scope.
Section G.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Notation i := (i0K ka + (nn - 2))%nat.
Definition rrOf (n : nat) (Gx : N) (R : list run) : side :=
  trailR (map (fun r => (fB P0 r - 2)%N) (map (lin3e92_inv.remT ka i) (seq 3 (n - 1))))
         ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Theorem trs_shape n Gx R l cf : (4 <= nn)%nat -> (1 <= n)%nat ->
  0 <= gOf ka nn -> 2 <= hOf ka nn ->
  TrS ka nn n Gx R l cf ->
  exists Ktop r0, cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0) + Z.to_nat (gOf ka nn))) *>
      mk6 *> [S0]^^(Z.to_nat (hOf ka nn)) *> rrOf n Gx R.
Proof.
  intros Hn Hn1 Hg Hh HI.
  destruct (trs_chr ka nn Hk Hfit n Gx R l cf Hn HI) as (Ktop & r0 & E & HK & HZ). cbv zeta in HZ.
  exists Ktop, r0. split; [exact E|]. split; [exact HK|]. rewrite HZ.
  rewrite (room_gOf ka nn Hk Hfit Hg), Nat2Z.id.
  unfold lin3e92_inv.rzC. replace n with (S (n - 1)) at 1 by lia. cbn [seq map trailR].
  assert (He : lin3e92_inv.expOK i 2).
  { unfold lin3e92_inv.expOK. destruct Hfit as [F1 F2]. unfold i0K. lia. }
  pose proof (fB_remT ka Hk i 2 (le_n _) He ltac:(unfold hOf in Hh; lia)) as EF.
  replace (N.to_nat (fB P0 (lin3e92_inv.remT ka i 2) - 2)) with (Z.to_nat (hOf ka nn)) by (unfold hOf; lia).
  unfold rrOf. reflexivity.
Qed.
End G.
End lin3e109_gh.
