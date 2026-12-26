From BusyCoq Require BB62 Helper.
From L3 Require lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e36_resK lin3e13_turn lin3e9_inv lin3e83_law lin3e35_cst lin3e35_wok lin3e20_asc lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e35_size lin3e92_inv lin3e33_trunc lin3e94_reg lin3e94_trunc.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Section E.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0v := (P0K ka).
Theorem trs_chr n Gx objs R l cf : (4 <= nn)%nat ->
  let i := (i0K ka + (nn - 2))%nat in
  TrS ka nn n Gx objs R l cf ->
  exists Ktop r0, cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(Z.to_nat (tok1 ka i - 2)) *>
      trailR (map (fun r => (fB P0v r - 2)%N) (rzT ka i n))
             ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den (runsT (PK ka) objs R) 0inf).
Proof.
  intros Hn i HI. unfold TrS, InvS in HI. fold i in HI.
  destruct HI as (X0 & HS & HX0 & Hne & (_ & HRg & _) & _ & EL30).
  pose proof (L30_tok ka nn Hk Hfit (nn - 2) ltac:(lia)) as L. fold i in L.
  assert (EX : Z.of_N X0 = tok1 ka i) by (unfold lin3e36_res.kcK in *; lia).
  assert (HXs : Forall (fun X => (2 <= X)%N) (map (fB P0v) (rzT ka i n))).
  { apply Forall_forall. intros X HX. apply in_map_iff in HX as (r & <- & Hr).
    rewrite Forall_forall in HRg. pose proof (fB_big P0v (hK ka) (clK ka) (hl_K ka Hk) (crK ka) (res_K ka Hk) ltac:(pose proof (P0_ge ka Hk); lia) r (HRg r Hr)) as [H _]. lia. }
  destruct (walk_chr _ _ _ _ _ _ _ HX0 HXs HS) as (Ktop & r0 & E & HK & HZ).
  exists Ktop, r0. split; [exact E|]. split; [exact HK|].
  rewrite HZ, map_map. replace (N.to_nat (X0 - 2)) with (Z.to_nat (tok1 ka i - 2)) by lia. reflexivity.
Qed.
End E.
