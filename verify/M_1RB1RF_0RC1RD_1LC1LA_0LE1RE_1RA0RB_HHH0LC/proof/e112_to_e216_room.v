(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d27_to_d36_late e109_to_e112_eb e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval
 e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e50_to_e87_run e56_to_e84_odd e63_to_e72_lev e70_to_e84_gen e74_to_e76_ev
 e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e93_to_e191_boundary e94_to_e109_gh e98_to_e106_ev e9_to_e16_pi r_to_t_count d0_to_e18_cycle.
From L3 Require lin3d38_level0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e112_cls.
Import lin3e109_alt lin3e98_inst lin3d18_frame lin3e35_kap lin3e56_memo lin3e72_ind lin3e51_wakef lin3e106_ev lin3e72_join lin3e70_step lin3e109_cst
 lin3e112_eb.
Local Open Scope Z_scope.
Notation qE m := (4 * lp (seqL m) + 11)%nat.
Notation gE m := (gOf (S m + 2)).
Notation hE m := (hOf (S m + 2)).
Notation IE m := (stopV (S m) (seqL m) - (gE m - Z.of_N (bneed (P0K (S m + 2)))))%Z.
Notation LamL m := (LamE (S m) (seqL m) (Z.to_nat (gE m)) (IE m)).
(* The blanks that the register of an odd height leaves at the pinch. *)
Notation aEB m := (levelTime (S m) (seqL m) + 3 * LamL m - 9 * Z.of_nat (qE m) + 1)%Z.
Definition eb_seq m (Em : Nat.even m = false) :=
  child_room (S m) (seqL m) (proj2 (even_S m Em)) (proj1 (even_S m Em)) (seq_level m).
Definition seq_ratio m := level_ratio (S m) (seqL m) (le_n_S 0 m (Nat.le_0_l m)) (seq_level m).
End lin3e112_cls.

Module lin3e130_ind.
Import lin3e93_sweep lin3e112_cls.
Local Open Scope Z_scope.
(* THE WOKEN REGISTER. At both parities the register of the stop wakes behind the frozen word, passes the marker and
   comes to this state in front of the list of the level. Where the level folds its value stays positive in the last gap and
   it goes on; where the level has a child the gap is too wide and it freezes. *)
Definition sEA (m : nat) : sst := (K1, [], S (qE m), 4 * IE m + 28 - hE m).
End lin3e130_ind.

Module lin3e112_join.
Import lin3e109_alt List lin3e136_gap lin3e107_cfold lin3e130_ind lin3e94_trunc lin3e98_inst lin3r_rules lin3r_round lin3t_round lin3k_phi
 lin3d18_frame lin3e16_child lin3e25_body lin3e35_kap lin3e56_memo lin3e72_ind lin3e76_res lin3e51_wakef lin3e9_inv lin3e17_any lin3e106_ev
 lin3e84_seq lin3e72_join lin3e109_gh lin3e109_cst lin3e93_sweep lin3e82_word lin3b1_jump lin3s7_blk lin3e112_cls lin3e95_even lin3e112_eb
 lin3e98_real lin3e106_cons lin3e91_sweep lin3e77_real lin3c3_marker lin3e96_ind lin3e76_gap.
Local Open Scope Z_scope.
Lemma Fin_trailR Gs : forall v, Fin v -> Fin (trailR Gs v).
Proof. induction Gs as [|G Gs IH]; intros v Hv; [exact Hv|]. cbn [trailR]. apply Fin_app, Fin_pow, IH, Hv. Qed.
Notation GE m :=
  (Z.to_nat (hE m - (4 * IE m + 12 * Z.of_nat (lp (seqL m)) + 68)) - lin3e58_hand.hcost (qE m))%nat.
Notation WcE m := (blkN (qE m - 1) (LpN (qE m - 1) - 4)).
Notation scE m := ((K1, [0%nat], (qE m - 1)%nat, Ew (WcE m) - Z.of_nat (GE m)) : sst).
Notation aEBN m := (Z.to_N (aEB m)).
(* The word of the child's register is the one that wakes in fzB (qE m). *)
Lemma wc_word m : regP [0%nat] (WcE m) = enc (phiO (qE m - 1) (2 * Lp (qE m - 1) - 3)).
Proof. pose proof (lin3c1_entry.Lp_ge5 (qE m - 1) ltac:(lia)). rewrite (top_code 3) by lia. f_equal. exact (top_blk 4 _). Qed.
Lemma wc_rep m : Rep (scE m) (WcE m) (N.of_nat (GE m)).
Proof.
  assert (HL : length (WcE m) = (qE m - 1)%nat) by apply blkN_length.
  split; [intro E; rewrite E in HL; cbn [length] in HL; lia|]. split; [exact HL|]. split; [reflexivity|].
  unfold Eh. cbn [hv]. lia.
Qed.
(* The last register of an odd height leaves this for the left end: a gap,
   and a frozen word in front of the room of the child. *)
Definition gapC m : Z := ZcE (S m) (seqL m) (Z.to_nat (gE m)) (IE m) - 1.
Definition leftC m (r : side) : Q * tape :=
  lin3d38_level0.Barr0 (lin3e23_body.retS (map N.to_nat (pinchK m)) ([S0]^^(Z.to_nat (gapC m)) *>
    fzB (qE m) (tc t1 *> [S0]^^(lin3e58_hand.hcost (qE m)) *> [S0]^^(GE m) *> r))).
(* The cells of the tape up to the list, with the register and the gap in front of it. *)
Definition wakeCost m := ClE (S m) (seqL m) + gE m + hE m + 4 * Z.of_nat (S (qE m)) - 23.
Theorem wake_join m n Gx R cf : let ka := (S m + 2)%nat in
  TrS ka (listEnd ka) n Gx R (lin3e451_pairs.leftFrom ka (listEnd ka) (Lres m)) cf ->
  exists U t G, Rep (sEA m) U G /\ hE m <= Z.of_N G + 32 * Z.of_nat (qE m) + 28 /\
    Z.of_nat (t + clS (sEA m) U) + Z.of_N G = wakeCost m /\
    progress tm cf (cfgS (sEA m) U (Lpin m) t ([S0]^^(N.to_nat G) *> rrOf ka n Gx R)).
Proof.
  intros ka HI. set (m0 := S m). set (l := seqL m). set (P0 := P0K ka). set (b := N.to_nat (bneed P0)).
  pose proof (seq_level m) as HL. fold m0 l in HL. assert (Hm : (1 <= m0)%nat) by (unfold m0; lia).
  destruct (level_ratio m0 l Hm HL) as (Q0 & G1 & G2 & G3 & G4 & _).
  assert (W : 8 * Z.of_nat (4 * lp l + 11) <= stopV m0 l - (gOf (m0 + 2) - Z.of_N (bneed (P0K (m0 + 2)))) /\
    stopV m0 l - (gOf (m0 + 2) - Z.of_N (bneed (P0K (m0 + 2)))) + 9 <= 4 * 4 ^ Z.of_nat (4 * lp l + 11) /\
    32 * Z.of_nat (4 * lp l + 11) + 28 <= hOf (m0 + 2)) by (clear - Q0 G3 G4; lia).
  destruct W as (W1 & W2 & G5). clear Q0 G3 G4.
  change (gOf (m0 + 2)) with (gE m) in *. change (hOf (m0 + 2)) with (hE m) in *. change (4 * lp l + 11)%nat with (qE m) in *.
  change (stopV m0 l - (gE m - Z.of_N (bneed (P0K (m0 + 2))))) with (IE m) in *. change (P0K (m0 + 2)) with P0 in *.
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  assert (Eb : Z.of_N (bneed P0) = Z.of_nat b) by (unfold b; lia).
  pose proof (trs_shape ka Hk n Gx R _ cf ltac:(change (0 <= gE m); clear - G1; lia) ltac:(change (2 <= hE m); clear - G5; lia) HI) as Start.
  change (gOf ka) with (gE m) in Start. change (hOf ka) with (hE m) in Start.
  set (g := Z.to_nat (gE m)) in *. set (h := Z.to_nat (hE m)) in *. set (rr := rrOf ka n Gx R) in *.
  assert (Eg : Z.of_nat g = gE m) by (unfold g; clear - G1; lia). assert (Eh : Z.of_nat h = hE m) by (unfold h; clear - G5; lia).
  destruct (stop_back m0 l Hm HL) as (w & c0 & ns & Hok & HLn & Cc & [d C4] & Ev & Cn & Back).
  pose proof (P0K_real m0 l Hm HL) as EP.
  assert (Row : lastRow ka = (c0 + (lastRow ka - c0))%nat) by (pose proof (row_long m0 l Hm HL) as RL; unfold ka; fold m0; clear - RL Cc; lia).
  assert (EL : cf -[tm]->+
    cfgR (stopBase m0 l) ns (regP [lin3e9_unit.hdd (Nat.even m0)] w) ([S0]^^(lastRow ka - c0) *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr))).
  { eapply evstep_progress_trans; [exact Start|].
    eapply progress_evstep_trans; [exact (last_return ka (stopStack m0 l) g _ Hk)|].
    rewrite Row at 1. rewrite lin3b1_jump.zeros_add. apply Back. }
  pose proof (proj2 (wake_real m0 l (Nat.even m0) w (N.of_nat (lastRow ka - c0)) _ c0 d Hm HL HLn Ev
    ltac:(unfold lastRow in *; change ka with (m0 + 2)%nat in *; rewrite EP in *; clear - Row; lia) C4 Cc (stop_range m0 l Hm HL))) as Wk. rewrite Nat2N.id in Wk.
  pose proof (Nfz_real ka Hk) as ENf. fold P0 in ENf.
  assert (Egb : Z.of_nat (g - b) = gE m - Z.of_N (bneed P0)) by (clear - G1 Eg Eb; lia).
  pose proof (after_marker _ (stopBase m0 l) (2 * lp l + 5) (Nat.even m0) w _ P0 (qE m) (stopV m0 l) ns g b h rr HLn ltac:(clear; lia) ltac:(change (1 <= P0K (m0 + 2))%nat; rewrite EP; clear; lia) ltac:(unfold b; clear - ENf; lia) EL Wk ltac:(clear - G1 Eg Eb; lia)) as M.
  cbv zeta in M. rewrite Egb, Eh in M.
  destruct (M ltac:(apply Nat2Z.inj; rewrite Nat2Z.inj_mod, Egb; exact G2) W1 W2 ltac:(clear - G5 Eh; lia)) as (U & t & c & Rp & _ & C & _ & Count & Run).
  exists U, t, (N.of_nat (h - c)). split; [exact Rp|]. split; [clear - C Eh; lia|].
  assert (Hc : (c <= h)%nat) by (clear - C G5 Eh; lia).
  split.
  { change (clS _ U) with (clS (sEA m) U) in Count. unfold wakeCost, ClE, KspE. pose proof (lin3e106_kc.kap2_P0 ka Hk) as K2. fold P0 in K2. fold m0 l.
    unfold lastRow in Row, Count. fold P0 in Row, Count. change (P0 = 2 * lp l + 3)%nat in EP. change (qE m) with (4 * lp l + 11)%nat in *.
    clear - Count Hc Eg Eh Cn Row K2 EP. change (m0 + 2)%nat with ka. change (S m + 2)%nat with ka in Eg, Eh. clearbody g h. lia. }
  rewrite Nat2N.id. exact Run.
Qed.
Theorem EB_join m n Gx R cf : Nat.even m = false -> let ka := (S m + 2)%nat in
  TrS ka (listEnd ka) n Gx R (lin3e451_pairs.leftFrom ka (listEnd ka) (Lres m)) cf ->
  progress tm cf (leftC m (rrOf ka n Gx R)).
Proof.
  intros Em ka HI. destruct (even_S m Em) as [He Hm]. pose proof (seq_level m) as HL.
  destruct (eb_seq m Em) as (Cost & _). destruct (seq_ratio m) as (Q0 & (G1 & _) & _ & (G3 & _) & _ & Room).
  rewrite He in Room. pose proof (hcost_le4 (qE m) ltac:(lia)) as Hc.
  destruct (wake_join m n Gx R cf HI) as (U & t & G & Rp & Wide & Count & Run).
  pose proof (need_law (S m) (seqL m) ltac:(lia) HL (IE m)) as Need.
  unfold wakeCost in Count.
  set (rr := rrOf ka n Gx R) in *. set (h := hE m) in *. set (I := IE m) in *. set (need := 4 * I + 12 * Z.of_nat (lp (seqL m)) + 68) in *.
  assert (Over : need + Z.of_nat (lin3e58_hand.hcost (qE m)) <= h) by (unfold need; clear - Q0 Room Hc; lia).
  assert (Paid : lin3e136_frz.gfrz (S (qE m)) (4 * I + 28 - h) = h - need) by (unfold lin3e136_frz.gfrz; clear - Need; lia).
  destruct (lin3e136_frz.freeze K1 (S (qE m)) (4 * I + 28 - h) U G ltac:(cbn [isV]; lia) Rp ltac:(clear - Wide Q0 G3; lia) ltac:(rewrite Paid; clear - Over; lia)
    (Lpin m) [] t rr) as (X & RF & CX).
  eapply progress_trans; [exact Run|]. eapply progress_trans; [exact RF|].
  rewrite Paid. unfold lin3e136_frz.freeze_tape. cbn [isV kT]. replace (S (qE m) - 1)%nat with (qE m) by lia.
  assert (F1 : 1 <= FF (2 * lp (seqL m) + 4)) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  assert (EX : X = S (Z.to_nat (gapC m))).
  { unfold gapC, ZcE in *. change (clS (sEA m) U) with (cl K1 [] U) in Count. cbn [tofs] in CX. fold I in Cost. fold I. clear - Count CX Cost F1 G1. lia. }
  rewrite EX.
  pose proof (lin3e52_even.walk_outX [] (map N.to_nat (pinchK m)) (repeat Tp (S (Z.to_nat (gapC m))))
    (fzB (qE m) ([S1] *> [S0]^^(Z.to_nat (h - need)) *> rr)) (pinchK_ge2 m) eq_refl) as W.
  rewrite lin3e13_turn.rs_tl0_rep in W. cbn [app] in W. unfold leftC.
  assert (EH : Z.to_nat (h - need) = (lin3e58_hand.hcost (qE m) + GE m)%nat) by (fold h I need; clear - Over; lia).
  rewrite EH, lin3b1_jump.zeros_add in W |- *. exact W.
Qed.
End lin3e112_join.

Module lin3e121_lev.
Import lin3e84_level lin3e109_num lin3e65_const lin3e69_lci lin3e56_memo lin3e72_ind lin3e84_seq lin3e72_join lin3e112_eb lin3e112_cls lin3e112_join.
Local Open Scope Z_scope.
Theorem eb_far m : Nat.even m = false ->
  let p' := lp (seqL (S m)) in exists Fb, Z.of_N (aEBN m) = turnPrice m + Z.of_N Fb /\
  4 ^ Z.of_nat p' <= Z.of_N Fb /\ Z.of_N Fb mod 4 = 1 /\
  Z.of_N Fb + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= lin3e22_fam.EvEOf p' (lin3e23_end.x0N (S (S m) + 2)) + 4.
Proof.
  intros Em p'. exists (Z.to_N (Z.of_N (aEBN m) - turnPrice m)).
  pose proof (proj1 (level_time (S m) (seqL m) ltac:(lia) (seq_level m))) as T. pose proof (Z.square_nonneg (lin3e16_child.FF (2 * lp (seqL m) + 4))) as T0.
  destruct (eb_seq m Em) as (_ & LM & L & U). cbv zeta in LM, L, U.
  destruct (even_S m Em) as [He Hm].
  destruct (level_size (S m) (seqL m) ltac:(lia) (seq_level m)) as (Pa & A21 & _). rewrite He in A21.
  destruct (lin3e74_c0.EV0_bd (S (S m)) (seqL (S m)) ltac:(lia) (seq_level (S m))) as [EB _].
  fold p' in EB. assert (Ep : S p' = qE m) by (unfold p'; rewrite lp_S; lia).
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL. rewrite Ep in EL.
  pose proof (pow4_lin p') as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 4 * 4 ^ Z.of_nat p') by (rewrite <- Ep, Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  assert (E16 : 4 ^ Z.of_nat p' <= 16 ^ Z.of_nat p') by (apply Z.pow_le_mono_l; lia).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  pose proof (turn_val m) as TV. cbv zeta in TV. rewrite aL_S in TV. fold p' in TV. lia.
Qed.
End lin3e121_lev.

Module lin3e200_size.
Import lin3e35_kap lin3e84_seq lin3e72_ind lin3e76_gap lin3e72_join lin3e112_cls lin3e56_memo lin3e74_cyc.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition base n := 4^Z.of_nat (lp (seqL (S n))).
(* All that the start of a line asks of the gap which the death leaves. *)
Definition last_gap n (gd:nat) : Prop :=
 Z.of_nat gd mod 4=2 /\ Z.of_nat gd<=140000*(base n*base n)*base n.
Lemma facts n :
 let t := lp (seqL (S n)) in let x := base n in
 1000000<=x /\ 3*Z.of_nat t+1<=x /\
 P0K (S (S n)+2)=(2*t+3)%nat /\ S (qE n)=(t+2)%nat.
Proof.
 intros t x. pose proof (seq_level (S n)) as B.
 split; [apply (P4_big (S (S n)) (seqL (S n)) ltac:(lia) B)|].
 split;[apply lin3e137_cnt.pow4_lin|].
 split;[apply (P0K_real (S (S n)) (seqL (S n)) ltac:(lia) B)|unfold t;rewrite lp_S;lia].
Qed.
End lin3e200_size.

Module lin3e216_room.
Import lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma compare_p4 p q : p<=q -> (p4 p<=p4 q)%Z.
Proof. intros. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
End lin3e216_room.
