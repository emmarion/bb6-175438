From BusyCoq Require BB62 Helper.
From L3 Require lin3m2_ahalf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_body lin3e23_seq lin3e65_lock lin3e69_easy lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e71_step lin3e22_stop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint oldM (ka p g0 : nat) (R0 : side) (j : nat) : side :=
  match j with
  | O => R0
  | S j' => lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(match j' with O => g0 | S _ => 4 + N.to_nat (GK ka j') end) *> oldM ka p g0 R0 j'
  end.
#[local] Set Default Proof Using "All".
Section Rold.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Variables (jw j0 : nat) (Fb0 : N) (R0 : side).
Hypothesis HW : winsB p (m0 + 5) jw (m0 + 2) j0 = true.
Hypothesis HG : Good m0 l 0 Fb0.
Local Notation g0 := (Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 0)).
Lemma RS_old j : (j <= k)%nat -> RS p gAn gBn (xqN (m0 + 2)) 0 Fb0 R0 j = oldM ka p g0 R0 j.
Proof.
  pose proof HR as (_ & HN & HL & HNA). pose proof HN as (Hp & HgA & HgB & HC).
  pose proof (k_le m0 l Hm HN HL) as KL. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  pose proof (RS_gap p c K (m0 + 2) gA gB (lNA l) 0 (m0 + 5) jw j0 k Fb0 Hp HgA HgB HC (kOK_KfL p Hp) HW ltac:(lia) ltac:(lia) ltac:(lia)
                (body_real m0 l Hm HN HL HNA Fb0 HG) R0) as HRG.
  induction j as [|j IH]; intro Hj; [reflexivity|].
  rewrite (HRG j ltac:(lia)), (IH ltac:(lia)). cbn [oldM]. do 2 f_equal.
  destruct j as [|i]; [reflexivity|]. rewrite (gap_nat m0 l Hm HN HL Fb0 i ltac:(lia)). reflexivity.
Qed.
Theorem RoldS_struct s : (1 <= s)%nat -> (s <= k)%nat ->
  RoldS p c K (m0 + 2) gA gB Fb0 s 4 R0 = [S0]^^(N.to_nat (GK ka s)) *> oldM ka p g0 R0 s.
Proof.
  intros H1 H2. pose proof HR as (_ & HN & HL & _). unfold RoldS. rewrite (RS_old s H2).
  replace s with (S (s - 1)) at 1 by lia. rewrite (gap_nat m0 l Hm HN HL Fb0 (s - 1) ltac:(lia)).
  replace (S (s - 1)) with s by lia. do 2 f_equal. lia.
Qed.
Theorem RoldO_struct : Nat.odd m0 = true ->
  RoldO m0 l Fb0 R0 = [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *> oldM ka p g0 R0 (i0K ka - 1).
Proof.
  intro Ho. pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (_ & I4 & IK).
  unfold RoldO. apply RoldS_struct; lia.
Qed.
Theorem RoldE_struct : (2 <= m0)%nat -> Nat.even m0 = true ->
  RoldE m0 l Fb0 R0 = [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *> oldM ka p g0 R0 (i0K ka - 1).
Proof.
  intros H2 He. pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l H2 He HN HL) as (_ & I4 & IK & _).
  unfold RoldE. apply RoldS_struct; lia.
Qed.
End Rold.
#[local] Unset Default Proof Using.
