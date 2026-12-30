From L3 Require Import b2_to_d1_level2 c2_to_c9_glue c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e21_to_e196_balance e22_to_e57_ev
 e25_to_e67_next e35_to_e702_origin e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e72_to_e76_num e74_to_e76_ev e74_to_e91_irr r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e19_cert lin3e35_kap lin3e36_deb lin3e55_off.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c2_coll lin3c2_phi lin3d24_leftend lin3d26_debris lin3e13_turn lin3e19_cert lin3e22_chk
 lin3e23_body lin3e23_seq lin3e25_body lin3e65_tp lin3e65_lock lin3e69_easy lin3e69_seq lin3e35_kap lin3e36_deb lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e55_chk lin3e76_gap lin3e76_odd.
Import lin3e56_memo lin3e63_step lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr lin3e55_chk lin3e69_stop lin3e76_num lin3e76_gap
 lin3e76_odd lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e23_end.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Import lin3e70_chk lin3e25_stop.
Section First.
Variables (m0 : nat) (l : Lv).
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation M2 := (S (S (lp l))).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation Fbs := (finalFb m0 l).
Definition counterG := G2E p c k gA gB.
Definition counterF :=
  let h := Z.to_N (aF M2 (p - 1) G1 - 2) in Fb2F p (st3E p c k gA gB h).
Definition LE : side :=
  ls (ls (LAZ p k gA gB KAc) [2; 3 + Z.to_nat (mRE p c k gA gB)]%nat)
     (toksF M2 p counterG counterF).
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Definition LOd : side := ls (LAZ p k gA gB KAc) (firstToks p K Gs Fbs).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Variables (jw j0 : nat) (Fb0 : N) (R0 : side).
Hypothesis HW : winsB p (m0 + 5) jw ka j0 = true.
Hypothesis HF : Fin R0.
Hypothesis HG : Good m0 l 0 Fb0.
Local Notation gap := (gapZ p c K ka gA gB Fb0).
Local Notation fb := (FbQ p c K ka gA gB 0 Fb0).
Local Notation kb := (map N.to_nat (lTkB l)).
(* Store the proved gap directly on each new right block. *)
Fixpoint history (i : nat) : side :=
  match i with
  | O => R0
  | S j => lin3m2_ahalf.WOv (2*p+4) *> [S0]^^(Z.to_nat (gap j)) *> history j
  end.
Lemma Fin_history i : Fin (history i).
Proof. induction i as [|i IH]; [exact HF|]. cbn [history]. apply Fin_app, Fin_pow, IH. Qed.
(* Check each cycle directly at its index. The previous cycle sets the
   gap on every positive index, leaving just the initial case to HG. *)
Lemma cycle_at i : (i < k)%nat ->
  CycOK p gAn gBn (Z.to_nat (lNA l)) 0 i (xqN ka i) (fb i) /\
  FbN p gAn gBn i (xqN ka i) = fb (S i).
Proof.
  intro Hi. pose proof HR as (_ & HN & HL & HNA). pose proof HN as (Hp & HA & HB & HC).
  pose proof (k_le m0 l Hm HN HL).
  apply (cyc_ok p c K ka gA gB (lNA l) Hp HA HB HC (kOK_KfL p Hp) (m0+5) jw j0 i (fb i) HW ltac:(lia) ltac:(lia) ltac:(lia)).
  - intros j Hj. apply (kOf_aff m0 l Hm HN HL j). lia.
  - apply (bounds_at m0 l Hm HN HL HNA i _ Hi).
    destruct i as [|i]; [exact HG|]. exact (good_S m0 l Hm HN HL i ltac:(lia)).
Qed.
Lemma to_stop :
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->* StopZ p c k gA gB Fbs KAc (history k).
Proof.
  pose proof HR as ((KA & KB & MA & MB & _) & HN & HL & _).
  pose proof HN as (Hp & HA & HB & HC). pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  destruct (kOK_ok p K (kOK_KfL p Hp)) as (_ & _ & Eg).
  assert (Run : forall i, (i <= k)%nat ->
    SA p KAc gAn gBn 0 Fb0 R0 -[tm]->* SA p KAc gAn gBn i (fb i) (history i)).
  { induction i as [|i IH]; intro Hi; [apply evstep_refl|].
    destruct (cycle_at i ltac:(lia)) as [C F].
    eapply evstep_trans; [exact (IH ltac:(lia))|]. apply progress_evstep.
    pose proof (cycle_runF p Hp KAc kb gAn gBn (Z.to_nat (lNA l)) 0 KA KB
      i (xqN ka i) (fb i) (history i) (Fin_history i) MA (MB 0%nat) C) as Step.
    rewrite Eg, F in Step. exact Step. }
  eapply evstep_trans; [exact (Run k (le_n k))|].
  assert (EndGap : fb k = Fbs) by (unfold finalFb; destruct k; [lia|reflexivity]).
  rewrite EndGap. exact (stop_ok p c gA gB KAc k _ _ Hp HA HB HC (kOf_aff m0 l Hm HN HL)).
Qed.
(* The two stops leave the same tape form, ending at k or k-1. *)
Theorem even_first_real : (2 <= m0)%nat -> Nat.even m0 = true ->
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->+
  cfgR LE 2 (enc (phiO (2*p+3) (2*Lp (2*p+3)-2)))
       ([S0]^^(N.to_nat (GK ka k)) *> history k).
Proof.
  intros H2 He. pose proof HR as (_ & HN & HL & _).
  eapply evstep_progress_trans; [exact to_stop|].
  apply (evenE m0 l H2 He HN HL Fbs (GK ka k) (history k) HR (proj2 (FbK_val m0 l Hm HR))).
  - exact (g1_law m0 l H2 He HN HL).
  - rewrite <- (P0K_real m0 l Hm HN HL). apply debc_K. lia.
  - apply Fin_history.
Qed.
Theorem odd_first_real : Nat.odd m0 = true ->
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->+
  cfgR LOd 2 (enc (phiO (2*p+3) (2*Lp (2*p+3)-2)))
       ([S0]^^(N.to_nat (GK ka (k-1))) *> history (k-1)).
Proof.
  intro Ho. pose proof HR as (_ & HN & HL & _). pose proof HN as (Hp & HA & HB & HC).
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  assert (Hk3 : (3 <= ka)%nat) by lia.
  destruct (FbK_val m0 l Hm HR) as [EFb F41].
  assert (EG : Gs = GsL p c gA gB (Nat.pred k)).
  { unfold GsL. replace (S (Nat.pred k)) with k by lia. reflexivity. }
  assert (HSt : stopB p (m0 + 5) (m0 + 5) K Gs Fbs = true).
  { rewrite EG. exact (stopB_odd m0 l Hm HN HL Fbs Ho F41). }
  assert (HPa : passB1 p (m0 + 5) K Gs Fbs = true).
  { rewrite EG. exact (passO m0 l Hm Ho HN HL Fbs EFb ltac:(lia)). }
  assert (Hdeb : debB (2 * p + 3) = true) by (rewrite <- (P0K_real m0 l Hm HN HL); exact (debB_K ka Hk3)).
  assert (Hcc : 4%nat = debc (2 * p + 3)) by (rewrite <- (P0K_real m0 l Hm HN HL); symmetry; exact (debc_K ka Hk3)).
  eapply evstep_progress_trans; [exact to_stop|]. unfold StopZ.
  assert (Top : history k = lin3m2_ahalf.WOv (2*p+4) *> [S0]^^(debc (2*p+3) + N.to_nat (GK ka (k-1))) *> history (k-1)).
  { replace k with (S (k-1)) at 1 by lia. cbn [history]. rewrite <- Hcc.
    replace (k-1)%nat with (S (k-2)) by lia. rewrite (gap_nat m0 l Hm HN HL Fb0 (k-2) ltac:(lia)). reflexivity. }
  rewrite Top, lpow_add, Str_app_assoc.
  rewrite <- (Z_N_nat (cUA c + zA p c gA gB k)). unfold LOd, LAZ.
  exact (stop_first p (m0+5) (m0+5) (m0+5) K Gs Fbs _ _ Hp HSt (kOK_KfL p Hp) HPa Hdeb).
Qed.
End First.
