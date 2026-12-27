(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d26_to_e65_const e16_to_e16_chk e17_to_f74_low e19_to_e21_chk
 e22_to_e55_even e25_to_e74_c0 e26_to_e485_digits e27_to_xv8_fall e35_to_e702_cancel e36_to_e78_old e55_to_e63_step e56_to_e57_ev e67_to_e72_word
 e68_to_e71_cert e72_climb_to_climb e72_to_e76_stop e74_to_e84_seq e83_to_e89_tokj e89_to_e701_range e98_to_e130_ind m1_to_m2_reent.
From L3 Require lin3e94_trunc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e196_child.
Import lin3d16_seeds lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e69_easy lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step lin3e67_step
 lin3e67_lock lin3e70_chk lin3e70_step lin3e70_real lin3e71_step lin3e72_lev lin3e72_run lin3e70_next lin3e72_num lin3e72_climb lin3e84_even
 lin3e76_num.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation F := (FF (2 * lp l + 4)).
Theorem pref_short t : F <= t ->
  evT p c k gA gB (WE m0) (Z.to_N t) = true /\ roomE p c k gA gB (Z.to_N t) = true.
Proof.
  intro Ht. destruct (factsE m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  pose proof (EV_bds m0 l Hm He HN HL) as (_ & _ & _ & EVhi).
  pose proof (atoms m0 l Hm He HN HL) as (_ & Qeq & _).
  assert (EVsharp : 15 * EvEF M2 p (G2E p c k gA gB) <= 4096 * 16 ^ Z.of_nat p) by lia.
  destruct (aE_val m0 l Hm He HN HL) as (_ & ELf & ECo & EDb).
  destruct (statsE m0 p Hm (lev_p m0 l ltac:(lia) HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & _).
  assert (EH : Z.of_N (Z.to_N t - 2) = t - 2) by lia.
  assert (H0 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N (Z.to_N t - 2)).
  { rewrite EH. lia. }
  pose proof (FbT_val m0 l Hm He HN HL _ H0) as EFb. rewrite EH in EFb.
  assert (H41 : (4100 <= FbT p c k gA gB (Z.to_N t - 2))%N) by lia.
  assert (EU : lin3e16_chk.U16c (2 * p + 4) 4 = 8 * LN_ (2 * p + 4) - 6 * Z.of_nat p - 12).
  { rewrite U16c_k by lia. rewrite A10. lia. }
  split.
  - unfold evT, WE. cbn [ek0 ej1 ejw]. apply and4.
    + apply N.leb_le. lia.
    + exact (bevE m0 l Hm He HN HL _ H0).
    + exact (offAllE m0 l Hm He HN HL _ H41).
    + unfold ovfB. apply Z.leb_le. rewrite ELf, ECo, EFb. lia.
  - unfold roomE, gsE, gF. rewrite ELf, ECo, EFb, EDb, EU. change (Z.of_nat 4) with 4.
    set (L2 := LN_ (2 * p + 4)) in *. clearbody L2.
    apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.
End Real.
Section Even.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1Z (lp l) (lc l) (kOf l) (lgA l) (lgB l) ++ map N.to_nat (lTkA l)).
Theorem pre_short (t : Z) : F <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (Z.to_N t) (t - tAzE l + eAz (S m0)).
Proof.
  intro Ht. pose proof HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (pref_short m0 l Hm He HN HL t Ht) as [HT HRm].
  pose proof (evC_real m0 l Hm He HR) as HC0. pose proof (chC_all m0 l Hm He HN HL) as HCh.
  pose proof (tA_lbE m0 l Hm He HN HL) as HtA. pose proof (lock_even m0 l Hm He HR) as HLk.
  pose proof (LN_allE l) as LN. apply Z.eqb_eq in LN.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  assert (HF0 : 0 <= F * F) by nia.
  assert (HF1 : 1 <= F) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  intros G X HX.
  destruct (pre_childE p c kk gA gB (lNA l) 0 (WE m0) KAc KBc HKA HKB MA (MB O) (Z.to_N t) G X HC0 HT HCh HRm HX)
    as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
  rewrite (Qn_pk m0 p Ep) in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [|split].
  - rewrite Z2N.id in Eg by lia. lia.
  - rewrite Z2N.id by lia. lia.
  - rewrite <- !app_assoc. exact Rn.
Qed.
End Even.
End lin3e196_child.

Module lin3e94_end.
Import lin3r_round lin3b2_rle lin3e35_kap lin3e35_hcr lin3e36_res lin3e36_resK lin3e13_turn lin3e9_inv lin3e83_law lin3e35_cst lin3e35_wok lin3e20_asc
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
End lin3e94_end.

Module lin3e109_gh.
Import lin3r_round lin3t_round lin3b2_rle lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e26_step Znumtheory Zpow_facts
 lin3e92_inv lin3e33_trunc lin3e94_trunc lin3e94_end lin3e9_inv lin3c3_marker lin3e109_cst.
Local Open Scope Z_scope.
Section G.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Notation i := (i0K ka + (nn - 2))%nat.
Definition rrOf (n : nat) (Gx : N) (objs : list obj) (R : list run) : side :=
  trailR (map (fun r => (fB P0 r - 2)%N) (map (lin3e92_inv.remT ka i) (seq 3 (n - 1))))
         ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den (runsT (PK ka) objs R) 0inf).
Theorem trs_shape n Gx objs R l cf : (4 <= nn)%nat -> (1 <= n)%nat ->
  0 <= gOf ka nn -> 2 <= hOf ka nn ->
  TrS ka nn n Gx objs R l cf ->
  exists Ktop r0, cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0) + Z.to_nat (gOf ka nn))) *>
      mk6 *> [S0]^^(Z.to_nat (hOf ka nn)) *> rrOf n Gx objs R.
Proof.
  intros Hn Hn1 Hg Hh HI.
  destruct (trs_chr ka nn Hk Hfit n Gx objs R l cf Hn HI) as (Ktop & r0 & E & HK & HZ). cbv zeta in HZ.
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
