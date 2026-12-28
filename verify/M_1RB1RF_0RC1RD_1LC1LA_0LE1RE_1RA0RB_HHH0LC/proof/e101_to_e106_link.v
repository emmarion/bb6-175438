(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d25_to_s5_absorb d27_to_d36_late e17_to_e54_endl
 e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e50_to_e54_e3end e50_to_e87_run e56_to_e71_step e56_to_e84_odd e61_to_e112_gap
 e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e96_ind e77_to_e98_inst e98_to_e106_ev r2_to_r6_sym
 r_to_t_count.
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
Local Notation F := (FF (2 * lp l + 4)).
Theorem pref_short t : F <= t ->
  evT p c k gA gB (WE m0) (Z.to_N t) = true /\ roomE p c k gA gB (Z.to_N t) = true.
Proof.
  intro Ht. destruct (factsE m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  pose proof (EV_bds m0 l Hm He HN HL) as (_ & _ & _ & EVhi).
  pose proof (atoms m0 l Hm He HN HL) as (_ & Qeq & _).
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
  pose proof (lock_even m0 l Hm He HR) as HLk.
  pose proof (LN_allE l) as LN. apply Z.eqb_eq in LN.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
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

Module lin3e101_root.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child
 lin3e23_body lin3e25_body lin3e67_pre lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e72_ind lin3e72_join lin3e84_even
 lin3e84_seq lin3e196_child lin3e91_sweep.
Lemma fzB_mk6 q R : lin3e51_wakef.fzB q R = mk6 *> [S0]^^0 *> ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. reflexivity. Qed.
Lemma Fin_fzrest q R : Fin R -> Fin ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. intro H. rewrite lin3b1_jump.rs_flat. apply (Fin_app [S1]). apply Fin_app. exact H. Qed.
Theorem child_short n (a : N) (G : nat) X : Nat.even n = false ->
  FF (2 * lp (seqL n) + 4) <= Z.of_N a + 2 -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N a + 2 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros En Ha HX. pose proof (memo_seq_closed n) as HR. pose proof HR as (HS & HN & HL & HNA).
  pose proof (lev_p (S n) (seqL n) ltac:(lia) HN HL) as Ep.
  assert (EQ : pk (S (S (S n))) = S (lp (seqL (S n)))) by (rewrite lp_S; cbn [pk Lp] in *; lia).
  destruct (even_S n En) as [He H2n].
  pose proof (pre_short (S n) (seqL n) H2n He HR (Z.of_N (a + 2)) ltac:(lia)) as PI.
  rewrite N2Z.id in PI.
  destruct (PI G X HX) as (sf & nf & gf & HsL & Eg & EN & Rn). rewrite EQ in HsL, Eg, Rn.
  exists sf, nf, gf. split; [exact HsL|]. unfold tAS. rewrite En. split; [lia|]. split; [lia|].
  change (retS ([2%nat; N.to_nat (a + 2)] ++ ?K) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K) v) in Rn.
  rewrite retS_two in Rn. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in Rn by lia.
  assert (EK1 : map N.to_nat (pinchK n) =
                K1Z (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n)) ++ map N.to_nat (lTkA (seqL n))).
  { destruct (evC_facts _ _ _ _ _ _ _ (evC_real (S n) (seqL n) H2n He HR)) as (_ & _ & _ & _ & _ & Haff & HmR0 & _).
    unfold pinchK. cbn [seqL]. rewrite En. cbn [lTkA nextE]. unfold nTkAe. cbn [app skipn]. unfold K1Z. rewrite !map_cons, map_app.
    destruct HN as (Hp & HgA & HgB & HCs). rewrite (deb_dstk _ _ _ _ Hp HgA HgB HCs _ Haff).
    replace (N.to_nat (reTokE (seqL n))) with (3 + Z.to_nat (mRE (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n))))%nat
      by (unfold reTokE; lia).
    reflexivity. }
  rewrite EK1. exact Rn.
Qed.
Theorem root_law n (Zc : N) R : Nat.even n = false ->
  16 * FF (2 * lp (seqL n) + 4) <= Z.of_N Zc + 1 -> Fin R ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N Zc + 1 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK n) ++ KA) (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB (S (lp (seqL (S n)))) R) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> lin3e51_wakef.fzB (S (lp (seqL (S n)))) R).
Proof.
  intros En HZ HR. set (q := S (lp (seqL (S n)))).
  assert (HF1 : 1 <= FF (2 * lp (seqL n) + 4)) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  destruct (child_short n (Zc - 1) 0 ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R) En ltac:(lia) (Fin_fzrest q R HR))
    as (sf & nf & gf & Hs & Eg & En' & Rn).
  exists sf, nf, gf. split; [exact Hs|]. split; [subst q; lia|]. split; [exact En'|].
  pose proof (pinchK_ge2 n) as HK.
  pose proof (lin3e52_even.walk_outX (map N.to_nat (pinchK n)) [] (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB q R)) as W.
  rewrite app_nil_r in W. cbn [app] in W.
  assert (ES : N.to_nat Zc = S (N.to_nat (Zc - 1))) by lia.
  specialize (W HK ltac:(rewrite ES; reflexivity)).
  rewrite ES in W at 2. rewrite rs_tl0_rep in W.
  unfold lin3w_wipe.CHr in *. rewrite lin3s3_vdesc.ls_app4 in Rn |- *.
  eapply progress_trans; [exact W|]. rewrite fzB_mk6. fold q in Rn. exact Rn.
Qed.
End lin3e101_root.

Module lin3e101_link.
Import lin3b1_jump lin3c1_entry lin3d18_frame lin3d24_leftend lin3e16_child lin3e67_step lin3e72_ind lin3e50_sweep lin3r_rules lin3r_round lin3t_round
 lin3e25_body lin3e51_wakef lin3e56_memo lin3e84_seq lin3e96_ind lin3e101_root lin3e101_hand lin3k_phi lin3s7_blk.
Definition qL (m : nat) : nat := S (lp (seqL (S m))).
Definition LamOf (m : nat) (Zc : N) : Z := tAS m - eAz (S (S m)) - Z.of_N Zc - 1.
Theorem frozen_to_sweep m Zc g2 rr : Nat.even m = false -> Fin rr ->
  16 * FF (2 * lp (seqL m) + 4) <= Z.of_N Zc + 1 ->
  (LamOf m Zc) mod 4 = 0 -> 4 <= LamOf m Zc -> LandOK (qL m) (LamOf m Zc) -> (lin3e58_hand.hcost (qL m) <= g2)%nat ->
  exists s' np, (1 <= s' <= 2 * Lp (qL m))%nat /\
    UO (qL m) t1 s' = LamOf m Zc /\ UO (qL m) t1 (s' - 1) = LamOf m Zc - 4 /\
    NF (blkS (qL m) s') /\ Z.of_nat np = tAS m - 3 * Z.of_nat s' /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA) (repeat Tp (N.to_nat Zc))
      (fzB (qL m) ([S1] *> [S0]^^g2 *> rr)) -[tm]->+
    lin3e50_sweep.rden (FO (qL m - 1) t1, 2 * LpN (qL m - 1) - 3, 2)%N (ls (Lpin m) (Kpar (qL m) s' ++ [O; np]))
      ([S0]^^(g2 - lin3e58_hand.hcost (qL m)) *> rr).
Proof.
  intros Hev HF HZ HM H4 HLd Hroom.
  set (q0 := qL m) in *. set (Lam := LamOf m Zc) in *.
  assert (HFR : Fin ([S1] *> [S0]^^g2 *> rr)) by (apply (Fin_app [S1]), Fin_pow, HF).
  destruct (root_law m Zc ([S1] *> [S0]^^g2 *> rr) Hev HZ HFR) as (sf & nf & gf & Hs & Eg & En & R2).
  change (S (lp (seqL (S m)))) with q0 in Hs, Eg, R2.
  assert (EL : UO q0 t1 sf - Z.of_nat gf = Lam) by (unfold Lam, LamOf; lia).
  assert (Hq1 : (2 <= q0)%nat) by (unfold q0, qL; rewrite lp_S; lia).
  assert (Eg2 : g2 = (lin3e58_hand.hcost q0 + (g2 - lin3e58_hand.hcost q0))%nat) by lia.
  rewrite Eg2 in R2 at 1 2.
  destruct (hand_law q0 q0 sf nf gf (g2 - lin3e58_hand.hcost q0) (Lpin m) rr ltac:(lia) Hq1 Hs ltac:(rewrite EL; exact HM) ltac:(rewrite EL; exact H4)
              ltac:(rewrite EL; exact HLd)) as (s' & Hs' & E1 & E2 & HN & R3).
  rewrite EL in E1, E2.
  exists s', (npar sf nf s'). split; [clear - Hs Hs'; subst q0; lia|]. split; [exact E1|]. split; [exact E2|]. split; [exact HN|].
  split; [unfold npar; lia|].
  rewrite Eg2 at 1. eapply progress_trans; [exact R2|].
  unfold lin3e50_sweep.rden.
  rewrite LpN_eq.
  replace (2 * N.of_nat (Lp (q0 - 1)) - 3)%N with (N.of_nat (2 * Lp (q0 - 1) - 3)) by lia.
  rewrite phiFN_eq. cbn [phiF fst snd].
  exact R3.
Qed.
End lin3e101_link.

Module lin3e106_link.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3e16_child lin3s7_blk lin3e25_body lin3e65_const lin3e35_kap
 lin3e55_off lin3e56_memo lin3e63_step lin3e72_ind lin3e55_chk lin3e69_stop lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res
 lin3e50_sweep lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e106_cons lin3e106_ev lin3e84_seq lin3e77_real lin3e91_sweep lin3e72_join
 lin3e76_stop lin3e76_num lin3e70_step lin3e96_ind lin3e101_hand lin3e101_link.
Lemma tAS_oddm m : Nat.even m = false -> tAS m = tAzE (seqL m).
Proof. intro E. unfold tAS. rewrite E. reflexivity. Qed.
Lemma qL_val m : qL m = (4 * lp (seqL m) + 11)%nat.
Proof. unfold qL. rewrite lp_S. lia. Qed.
Lemma FbStop_real m Fb1 : Nat.even m = false -> FbReal (S m) (seqL m) (FbStop m Fb1).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e69_stop.kOf_ge2 (S m) (seqL m) ltac:(lia) HN HL) as K2.
  pose proof (FbK_real (S m) (seqL m) Hm He HR 0 ltac:(lia) Fb1) as X. rewrite Nat.sub_0_r in X. exact X.
Qed.
Lemma LamOf_E m g I Zc : Nat.even m = false -> Z.of_N Zc = ZcE (S m) (seqL m) g I -> LamOf m Zc = LamE (S m) (seqL m) g I.
Proof. intros Em EZ. unfold LamOf, LamE. rewrite (tAS_oddm m Em), EZ. reflexivity. Qed.
Theorem even_end_to_sweep m Fb1 Ktop W0 r0 g h rr : Nat.even m = false -> Fin rr ->
  let l := seqL m in let p := lp l in let P0 := P0K (S m + 2) in let nn := (kOf l - i0K (S m + 2))%nat in
  let Fb := FbStop m Fb1 in
  let rhoa := rk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in let na := nk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in
  let Wa := Wk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (S m + 2) (kOf l))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  Forall (le 2%nat) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 12 * Z.of_nat p + 68 in
  need + Z.of_nat (lin3e58_hand.hcost q) <= Z.of_nat h ->
  16 * FF (2 * p + 4) <= Z.of_nat g + 1 ->
  ClE (S m) l + Z.of_nat g + Z.of_nat h + 4 <= tAzE l + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 ->
  let Lam := LamE (S m) l g I in
  LandOK q Lam ->
  Lam mod 4 = 0 /\ 4 <= Lam /\
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = Lam /\ UO q t1 (s' - 1) = Lam - 4 /\ NF (blkS q s') /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\
    lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
    lin3e50_sweep.rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(Z.to_nat (Z.of_nat h - need) - lin3e58_hand.hcost q) *> rr).
Proof.
  intros Em HFin l p P0 nn Fb rhoa na Wa G1 F2 V q b HK HW Hrs Hg Hg4 I H1 H2 Hh need Hroom HFF HL4 Lam HLand.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR. fold l in HR.
  pose proof (FbStop_real m Fb1 Em) as HF. fold l Fb in HF.
  assert (HI0 : 0 <= I) by lia.
  assert (Hb : need <= Z.of_nat h) by lia.
  pose proof (zc_even (S m) l Fb Ktop W0 r0 g h rr Hm He HR HF) as ZC. cbv zeta in ZC.
  rewrite (need_even (S m) l Hm He HR Fb HF) in ZC.
  rewrite (zcgen_even (S m) l Hm He HR Fb HF g) in ZC.
  destruct (ZC HK HW Hrs Hg Hg4 H1 H2 Hh Hb) as [Z0' R1'].
  assert (EZc : KspE (S m) l + 3 * Z.of_N (GK (S m + 2) (kOf l)) + 16 * Z.of_nat (lp l) + 44 + Z.of_nat g + need = ZcE (S m) l g I)
    by (unfold ZcE, ClE, need, p; (clear - I l;lia)).
  assert (Z0 : 0 <= ZcE (S m) l g I) by (rewrite <- EZc; exact Z0').
  assert (R1 : lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
     lin3w_wipe.CHr (LbotE l Fb) [] (repeat Tp (Z.to_nat (ZcE (S m) l g I))) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)))
    by (rewrite <- EZc; exact R1').
  clear ZC Z0' R1'.
  assert (HgB : (N.to_nat (bneed (P0K (S m + 2))) <= g)%nat) by (fold P0 b; lia).
  pose proof (g_mod4 (S m) l Hm He HR Fb HF g HgB Hg4) as Hg1.
  pose proof (lamE_mod4 (S m) l Hm He HR Fb HF g I Hg1) as HM. fold Lam in HM.
  pose proof (lamE_ge4 (S m) l Hm He HR Fb HF g I h ltac:(fold p need; (clear - Hb need;lia)) ltac:(fold p; (clear - HL4 l p;lia))) as HG4. fold Lam in HG4.
  split; [exact HM|]. split; [exact HG4|].
  assert (EZN : Z.of_N (Z.to_N (ZcE (S m) l g I)) = ZcE (S m) l g I) by (clear - Hg I Z0 b l p q;lia).
  pose proof (LamOf_E m g I _ Em EZN) as ELam. fold l Lam in ELam.
  pose proof (qL_val m) as Eq. fold l p q in Eq.
  destruct (frozen_to_sweep m (Z.to_N (ZcE (S m) l g I)) (Z.to_nat (Z.of_nat h - need)) rr Em HFin) as (s' & np & Hs & E1 & E2 & HNF & Enp & R2).
  - fold l p. rewrite EZN. apply (zcE_F (S m) l Hm He HR Fb HF g I HI0 HFF).
  - rewrite ELam. exact HM.
  - rewrite ELam. exact HG4.
  - rewrite ELam, Eq. exact HLand.
  - rewrite Eq. clear - Hg Hroom b need p q;lia.
  - rewrite ELam, Eq in *. exists s', np. split; [exact Hs|]. split; [exact E1|]. split; [exact E2|]. split; [exact HNF|].
    split; [rewrite Enp, (tAS_oddm m Em); reflexivity|].
    eapply progress_trans; [exact R1|]. pose proof (leftE m Fb Em) as EL. fold l in EL. rewrite EL. rewrite Z_N_nat in R2. exact R2.
Qed.
End lin3e106_link.
