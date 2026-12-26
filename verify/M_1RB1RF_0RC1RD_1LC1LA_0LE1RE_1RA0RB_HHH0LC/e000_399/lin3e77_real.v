From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e19_can lin3e21_pass lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d24_leftend lin3d26_debris lin3e21_chk lin3s7_blk lin3e23_body lin3e23_seq lin3e19_land lin3e65_lock lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e55_chk lin3e76_stop lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e50_sweep lin3e51_wakef lin3e58_eb lin3e77_end.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stk_nil D : stk D = [] -> D = [].
Proof. unfold stk. intro H. destruct D as [|d D]; [reflexivity|]. cbn [map rev] in H. destruct (rev (map (fun x => x + 2) D)); discriminate. Qed.
Lemma WOv_fzB P X : 1 <= P -> lin3m2_ahalf.WOv (S P) *> X = fzB P X.
Proof. intro HP. unfold lin3m2_ahalf.WOv. rewrite Str_app_assoc, <- lin3b1_jump.rs_flat. exact (wov_fzB P X HP). Qed.
Lemma last_chunk ka nn : 3 <= ka -> fitsK ka nn ->
  rnd (Wk (P0K ka) (dK ka) (G0K ka) nn) = (blk (S (P0K ka)) (rk (P0K ka) (dK ka) (G0K ka) nn), false, true) /\
  rk (P0K ka) (dK ka) (G0K ka) nn < Lp (S (P0K ka)).
Proof.
  intros Hk Hfit. pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.resB_e19 (P0K ka) (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia.
  destruct Ch as (Ha & Hr & _). split; assumption.
Qed.
#[local] Set Default Proof Using "All".
Section OddEnd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation nn := (kOf l - i0K (m0 + 2) - 1)%nat.
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Local Notation Fbs Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l)).
Local Notation P0 := (P0K (m0 + 2)).
Local Notation rhoa := (rk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Local Notation na := (nk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Local Notation Wa := (Wk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Definition LbotO : side := ls 0inf (lin3d26_debris.dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ lin3d24_leftend.KA).
Definition specO (Fb0 : N) : option (rst * N) :=
  specSt (2 * p + 5) (wJs p K Gs (Fbs Fb0)) (Z.to_N (cntZ p K Gs (Fbs Fb0))).
Theorem end_odd Fb0 st cs Ktop W0 r0 g Z :
  specO Fb0 = Some (st, cs) ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> (N.to_nat cs <= 3 * rhoa + na + 6)%nat ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden st LbotO ([S0]^^(3 * rhoa + na + 6 - N.to_nat cs) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros HS HK HW Hc HZ. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  destruct (last_chunk ka nn ltac:(lia) FT) as [Ha Hr].
  unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  destruct (stk (dg (wJs p K Gs (Fbs Fb0)))) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|].
  pose proof (end_turn (S P0) Wa rhoa na (2 * p + 5) _ s K' _ st cs LbotO Ktop W0 r0 g Z HK HW Ha Hr Es HS Hc HZ) as X.
  rewrite (WOv_fzB P0) in X by (rewrite (P0K_real m0 l Hm HN HL); lia).
  unfold LOd, LO, firstToks. rewrite Es. cbn [resN]. rewrite Z_N_nat in X. exact X.
Qed.
End OddEnd.
Section EvenEnd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation nn := (kOf l - i0K (m0 + 2))%nat.
Local Notation P0 := (P0K (m0 + 2)).
Local Notation rhoa := (rk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation na := (nk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation Wa := (Wk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation G1 Fb := (G1F (lp l) (ost2 (oE l Fb))).
Local Notation F2 Fb := (Fb2F (lp l) (ost3 (oE l Fb))).
Definition LbotE (Fb : N) : side :=
  ls (LAZ p k (lgA l) (lgB l) KAc) [2; 3 + Z.to_nat (mRzF p (oe (oE l Fb)))]%nat.
Definition specE (Fb : N) : option (rst * N) :=
  specSt (S (S p) + p + 3) (wJF (S (S p)) p (G1 Fb) (F2 Fb)) (Z.to_N (cntF (S (S p)) p (G1 Fb) (F2 Fb))).
Theorem end_even Fb st cs Ktop W0 r0 g Z :
  specE Fb = Some (st, cs) ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> (N.to_nat cs <= 3 * rhoa + na + 6)%nat ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden st (LbotE Fb) ([S0]^^(3 * rhoa + na + 6 - N.to_nat cs) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros HS HK HW Hc HZ. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  destruct (last_chunk ka nn ltac:(lia) FT) as [Ha Hr].
  unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  destruct (stk (dg (wJF (S (S p)) p (G1 Fb) (F2 Fb)))) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|].
  pose proof (end_turn (S P0) Wa rhoa na (S (S p) + p + 3) _ s K' _ st cs (LbotE Fb) Ktop W0 r0 g Z HK HW Ha Hr Es HS Hc HZ) as X.
  rewrite (WOv_fzB P0) in X by (rewrite (P0K_real m0 l ltac:(lia) HN HL); lia).
  unfold LE, toksF. rewrite Es. cbn [resN]. rewrite Z_N_nat in X. exact X.
Qed.
End EvenEnd.
#[local] Unset Default Proof Using.
Definition rkN (P : nat) (d G0 : N) (k : nat) : N := valW (lin3e21_res.Bk P d G0 k).
Definition nkN (P : nat) (d G0 : N) (k : nat) : N :=
  (3 + (3 * (lin3e21_pass.s0N P - (valW (lin3e21_res.wk P d G0 k) + lin3e19_land.offO P (lin3e19_can.hOf P (lin3e21_res.Yk P d G0 k)))) + 2))%N.
Definition gapEnd (ka nn : nat) (cs : N) : N := (3 * rkN (P0K ka) (dK ka) (G0K ka) nn + nkN (P0K ka) (dK ka) (G0K ka) nn + 6 - cs)%N.
Lemma gapEnd_nat ka nn cs :
  (3 * rk (P0K ka) (dK ka) (G0K ka) nn + nk (P0K ka) (dK ka) (G0K ka) nn + 6 - N.to_nat cs)%nat = N.to_nat (gapEnd ka nn cs).
Proof. unfold gapEnd, rkN, nkN, rk, nk. lia. Qed.
Lemma small_le4 (a b : nat) : (N.to_nat 4 <= 3 * a + b + 6)%nat.
Proof. lia. Qed.
