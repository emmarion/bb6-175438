(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d40_to_r20_jumpc
 e12_to_e17_bval e16_to_e16_chk e196_balance_to_balance e22_aend_to_aend e22_to_e122_dig e22_to_e23_val2 e22_to_e55_even e23_to_e56_k5 e25_to_e74_c0
 e26_to_e485_digits e29_to_e67_alg e36_to_e78_old e48_to_e88_norm e50_to_e87_run e52_to_e53_q3 e54_to_e121_law e55_to_e63_step e56_to_e57_ev
 e67_to_e72_word e68_to_e71_cert e72_to_e74_stk e72_to_e76_stop e74_to_e78_seq e74_to_e84_seq e77_to_perf_ta e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_rec.
Import lin3e23_seq lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e56_k5 lin3e63_inst lin3e67_inst lin3e72_ind.
Definition cEqb (a b : cst) : bool :=
  (cUA a =? cUA b) && (cUB a =? cUB b) && (cCA a =? cCA b) && (cCB a =? cCB b) && (cTA a =? cTA b) && (cTB a =? cTB b) && (cKd a =? cKd b).
Lemma cEqb_eq a b : cEqb a b = true -> a = b.
Proof.
  destruct a, b. unfold cEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end. subst. reflexivity.
Qed.
Definition fullEqb (a b : Lv) : bool :=
  stEqb a b && cEqb (lc a) (lc b) && N.eqb (lgSA a) (lgSA b) && Nat.eqb (lnB a) (lnB b) && Nat.eqb (lnA a) (lnA b).
Lemma fullEqb_eq a b : fullEqb a b = true -> a = b.
Proof.
  destruct a as [p1 c1 gA1 gB1 NA1 TA1 TB1 sB1 sA1 nB1 nA1], b as [p2 c2 gA2 gB2 NA2 TA2 TB2 sB2 sA2 nB2 nA2].
  unfold fullEqb, stEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  match goal with H : cEqb _ _ = true |- _ => apply cEqb_eq in H; rename H into Ec end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : lNeqb _ _ = true |- _ => apply lNeqb_eq in H
  end. subst. reflexivity.
Qed.
Definition setM (l : Lv) (nB nA : nat) : Lv :=
  mkLv (lp l) (lc l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l) (lgSA l) nB nA.
Theorem seq0_eq : seqL 0 = lv3.
Proof. reflexivity. Qed.
Lemma seq1_chk : fullEqb (seqL 1) (setM lv4 0 0) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem seq1_eq : seqL 1 = setM lv4 0 0.
Proof. exact (fullEqb_eq _ _ seq1_chk). Qed.
Lemma seq2_chk : fullEqb (seqL 2) (setM lv5 0 0) = true.
Proof.
  assert (E : seqL 2 = lin3e70_step.nextE 3 (seqL 1)) by reflexivity.
  assert (Ek : lin3e63_step.kOf (setM lv4 0 0) = 486%nat) by (rewrite <- lin3e69_inst.kOf4; unfold setM, lin3e63_step.kOf; reflexivity).
  destruct lin3e71_step.real4r as (_ & HN & HL & _). rewrite E, seq1_eq, lin3perf_ta.nextE_k, (lin3perf_ta.tAzE_short 2 (setM lv4 0 0) (le_n 2) eq_refl HN HL), Ek.
  vm_cast_no_check (eq_refl true).
Qed.
Theorem seq2_eq : seqL 2 = setM lv5 0 0.
Proof. exact (fullEqb_eq _ _ seq2_chk). Qed.
Theorem seq1_fields : lp (seqL 1) = lp lv4 /\ lc (seqL 1) = lc lv4 /\ lgA (seqL 1) = lgA lv4 /\ lgB (seqL 1) = lgB lv4 /\ lNA (seqL 1) = lNA lv4 /\
  lTkA (seqL 1) = lTkA lv4 /\ lTkB (seqL 1) = lTkB lv4 /\ lgSB (seqL 1) = lgSB lv4 /\ lgSA (seqL 1) = lgSA lv4.
Proof. rewrite seq1_eq. repeat split. Qed.
End lin3e74_rec.

Module lin3e91_sweep.
Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3d38_level0 lin3e17_val lin3e63_step lin3e70_chk lin3e70_step lin3e72_ind lin3e72_join lin3e55_chk
 lin3e50_sweep lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e23_body lin3e25_body lin3d25_train lin3e50_btrain lin3e56_memo lin3e60_c0
 lin3e84_even lin3e84_seq lin3e74_stk lin3e77_real.
Lemma pinchK_ge2 n : Forall (le 2%nat) (map N.to_nat (pinchK n)).
Proof.
  destruct (memo_seq_closed (S n)) as ((HKA & _) & _).
  rewrite top_token in HKA. cbn [map] in HKA.
  apply Forall_inv_tail in HKA. apply Forall_inv_tail in HKA. exact HKA.
Qed.
Lemma forallb_of K : Forall (le 2%nat) (map N.to_nat K) -> forallb (N.leb 2) K = true.
Proof.
  induction K as [|t K IH]; intro H; [reflexivity|]. cbn [map] in H. cbn [forallb].
  apply andb_true_intro. split; [apply N.leb_le; pose proof (Forall_inv H); lia | apply IH, (Forall_inv_tail H)].
Qed.
Theorem leftO n : Nat.even n = true -> LbotO (seqL n) = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. unfold LbotO. rewrite (pinchK_odd n E), map_app, deb_seq, <- app_assoc. reflexivity.
Qed.
Theorem leftE n Fb : Nat.even n = false -> LbotE (seqL n) Fb = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. destruct (even_S n E) as [He H2n]. pose proof (memo_seq_closed n) as HR.
  destruct (evC_facts _ _ _ _ _ _ _ (evC_real (S n) (seqL n) H2n He HR)) as (_ & _ & _ & _ & _ & _ & HmR0 & _).
  unfold LbotE, lin3e55_chk.LAZ. rewrite (pinchK_even n E), !map_app, deb_seq. cbn [map app].
  replace (N.to_nat (reTokE (seqL n))) with (3 + Z.to_nat (mRE (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n))))%nat
    by (unfold reTokE; lia).
  rewrite <- lin3s3_vdesc.ls_app4. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.
Section Odd.
Variables (n : nat) (P : nat) (s c : N).
Hypothesis HP : (2 <= P)%nat.
Hypothesis Hs1 : (1 <= s)%N.
Hypothesis Hs2 : (s <= 2 * LpN P)%N.
Definition aO : N := (4 + 3 * s + c)%N.
Definition XO : side := retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 lin3e52_odd.WdV) 0inf).
Lemma freeO_some : lin3e52_odd.freeO (FVO P, s, c) (pinchK n) = Some (P, lin3e52_odd.tok s c).
Proof.
  cbn [lin3e52_odd.freeO].
  replace (Nat.leb 2 P) with true by (symmetry; apply Nat.leb_le; exact HP).
  replace (1 <=? s)%N with true by (symmetry; apply N.leb_le; exact Hs1).
  replace (s <=? 2 * lin3e0_fastphi.LpF P)%N with true by (symmetry; apply N.leb_le; rewrite lin3e0_fastphi.LpF_eq; exact Hs2).
  rewrite (forallb_of _ (pinchK_ge2 n)). reflexivity.
Qed.
Lemma Fin_XO : lin3e25_body.Fin XO.
Proof. apply lin3e53_link.Fin_retS. apply lin3e53_link.Fin_rs. Qed.
Theorem sweepO_pinch :
  lin3e50_sweep.rden (FVO P, s, c) (ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA)) 0inf -[tm]->+
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat aO) *> mk6 *> [S0]^^0 *> XO)).
Proof.
  pose proof (lin3e52_odd.freeO_ok _ _ _ _ freeO_some) as R.
  rewrite lin3e53_link.toksO_split in R by (unfold lin3e52_odd.tok; lia).
  replace (lin3e52_odd.tok s c - 2)%N with aO in R by (unfold lin3e52_odd.tok, aO; lia).
  exact R.
Qed.
End Odd.
Section Even.
Variables (P:nat) (q sp np:nat) (g:nat).
Definition aE : N := N.of_nat (7 + 3 * sp + np).
Definition XE : side := retS (lin3e51_blife.dstk (q - 1)) (rs [T0] ([S1] *> [S0]^^g *> lin3e52_even.fzV P 0inf)).
Lemma Fin_XE : lin3e25_body.Fin XE.
Proof.
  apply lin3e53_link.Fin_retS. rewrite rs_flat. apply lin3e25_body.Fin_app. apply (lin3e25_body.Fin_app [S1]).
  apply lin3e25_body.Fin_pow. apply lin3e61_bnd.Fin_fzV61.
Qed.
End Even.
End lin3e91_sweep.

Module lin3e79_room.
Import lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3d25_comp lin3d27_death lin3e22_chk lin3e65_lock lin3e35_kap lin3e35_cst lin3e56_memo
 lin3e72_ind lin3e74_c0 lin3e23_end lin3e23_val3 lin3e74_rec.
Lemma UO_le P s : (s <= 2 * Lp P)%nat -> lin3d18_frame.UO P t1 s <= 4 * Z.of_nat s.
Proof.
  induction s as [|s IH]; intro Hs; [rewrite lin3d18_frame.UO_zero; lia|].
  destruct (lin3d18_frame.UO_step P t1 (S s) (or_intror eq_refl) ltac:(lia)) as (c & E & Hc & _).
  replace (S s - 1)%nat with s in E by lia. specialize (IH ltac:(lia)). lia.
Qed.
Lemma KdU_bnd q : (1 <= q)%nat -> lin3d27_death.Kd q + lin3d25_comp.Uout q + 4 <= 10 * Z.of_N (LpN q).
Proof.
  intro Hq. rewrite <- lin3m2_rcfg.KdF_eq, <- lin3s6_kd.KdC_eq, (lin3e35_cst.KdC_gen q Hq).
  pose proof (UO_le q (2 * Lp q - 2) ltac:(lia)) as U. fold (lin3d25_comp.Uout q) in U.
  pose proof (LpN_eq q) as EL. pose proof (Lp_pos q). lia.
Qed.
Definition roomNeed (n : nat) : Z :=
  let p := lp (seqL n) in let K := KfL p in
  10 * Z.of_N (LpN (P0K (S n + 2))) + 4 + (EvEK p (lin3e23_end.x0N (S n + 2)) + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gBv K)) + Z.of_N (cOvv K).
Theorem room_all n Fb0 : roomNeed n <= Z.of_N Fb0 ->
  lin3d27_death.Kd (P0K (S n + 2)) + lin3d25_comp.Uout (P0K (S n + 2)) + 4 <=
  gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Proof.
  unfold roomNeed, gK. cbv zeta. intro H.
  pose proof (KdU_bnd (P0K (S n + 2)) ltac:(unfold P0K; lia)). lia.
Qed.
Definition roomB (n : nat) (Fb0 : N) : bool := (roomNeed n <=? Z.of_N Fb0) && (4100 <=? Fb0)%N &&
  (EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20 <=? Z.of_N Fb0).
Lemma roomB_ok n Fb0 : roomB n Fb0 = true -> roomNeed n <= Z.of_N Fb0 /\ Good0 (S n) (seqL n) Fb0.
Proof.
  unfold roomB. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H3. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2 | exact H3].
Qed.
Lemma room3 : roomB 0 lin3e23_val2.Fb00_e2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma room4 : roomB 1 lin3e23_val3.Fb00_e3 = true.
Proof. unfold roomB, roomNeed. rewrite seq1_eq. cbn [lp setM]. vm_compute. reflexivity. Qed.
End lin3e79_room.

Module lin3e91_chain.
Import lin3b1_jump lin3c3_marker lin3d25_comp lin3d26_debris lin3d27_death lin3d38_level0 lin3e65_lock lin3e35_kap lin3e63_step lin3e72_ind
 lin3e72_join lin3e74_cyc lin3e74_c0 lin3e76_res lin3r_rules lin3r_round lin3e22_chk lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e56_memo
 lin3e78_old lin3e16_res lin3e79_room lin3e84_seq lin3e78_seq.
Definition DthO (n : nat) (Fb1 : N) (i cnt gd : nat) (R : side) : Q * tape :=
  lin3w_wipe.CHr (resN (LOd (S n) (seqL n) Fb1) (map (chk (S n + 2)) (seq i cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S n + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition DthE (n : nat) (Fb1 : N) (i cnt gd : nat) (R : side) : Q * tape :=
  lin3w_wipe.CHr (resN (LE (seqL n) (FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 Fb1 (kOf (seqL n))))
                       (map (chk (S n + 2)) (seq i cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S n + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition Fb1R (n : nat) : N :=
  Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n))).
Definition gfar (n : nat) (Fb0 : N) : Z := gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Definition thrD (n : nat) : Z := cFS n + roomNeed (S n).
Lemma roomNeed_eq n : roomNeed n = 10 * Z.of_N (LpN (P0K (S n + 2))) + EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20.
Proof.
  destruct (memo_seq_closed n) as (_ & HN & HL & _).
  pose proof (gK_val (S n) (seqL n) ltac:(lia) HN HL (lin3e23_end.x0N (S n + 2)) 0) as E.
  unfold gK in E. unfold roomNeed. cbv zeta. change (Z.of_N 0) with 0 in E. lia.
Qed.
Lemma thrD_ge n : thrS n <= thrD n.
Proof. unfold thrD, thrS. rewrite roomNeed_eq. lia. Qed.
Lemma reg_prem n (a : N) : thrD n <= Z.of_N a ->
  cFS n <= Z.of_N a /\ Good0 (S (S n)) (seqL (S n)) (Z.to_N (Z.of_N a - cFS n)) /\
  lin3d27_death.Kd (P0K (S (S n) + 2)) + lin3d25_comp.Uout (P0K (S (S n) + 2)) + 4 <= gfar (S n) (Z.to_N (Z.of_N a - cFS n)).
Proof.
  intro H. pose proof (thrD_ge n) as T. pose proof (thr_ge n) as T2.
  assert (Hc : cFS n <= Z.of_N a) by lia.
  split; [exact Hc|]. split; [exact (proj2 (good0_iff n a Hc) ltac:(lia))|].
  apply room_all. unfold thrD in H. lia.
Qed.
Section Reg.
Variables (n : nat) (a : N) (G : nat) (X : side).
Hypothesis Ha : thrD n <= Z.of_N a.
Hypothesis HX : lin3e25_body.Fin X.
Local Notation Fb0 := (Z.to_N (Z.of_N a - cFS n)).
Local Notation P0 := (P0K (S (S n) + 2)).
Local Notation Rf := (mk6 *> [S0]^^G *> X).
Lemma Fin_Rf : lin3e25_body.Fin Rf.
Proof using HX. apply lin3e25_body.Fin_app; apply lin3e25_body.Fin_pow; exact HX. Qed.
Theorem pinch_death_e : Nat.even n = true ->
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthE (S n) (Fb1R (S n)) 0 (S (kOf (seqL (S n)))) gd Rf.
Proof using Ha HX.
  intro He. destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  destruct (start_death_even (S n) Fb0 Rf Ho Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
Theorem pinch_death_o : Nat.odd n = true ->
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthO (S n) (Fb1R (S n)) 0 (kOf (seqL (S n))) gd Rf.
Proof using Ha HX.
  intro Ho. destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  assert (He : Nat.even (S n) = true) by (rewrite Nat.even_succ; exact Ho).
  destruct (start_death_odd (S n) Fb0 Rf He Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
End Reg.
End lin3e91_chain.

Module lin3e96_ind.
Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3e65_lock lin3e63_step lin3e72_ind lin3e76_res lin3e36_res lin3e50_sweep lin3r_round lin3t_round
 lin3k_phi lin3e23_seq lin3e25_body lin3e51_wakef lin3e56_memo lin3e84_seq lin3e77_real lin3e91_sweep lin3e91_chain.
Definition Lpin (n : nat) : side := ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Inductive far : Type :=
| FarO (P : nat)
| FarE (P q g : nat)
| FarI (Pb : nat) (g' : N) (P : nat).
Definition farS (f : far) : side :=
  match f with
  | FarO P => mk6 *> [S0]^^0 *> XO P
  | FarE P q g => mk6 *> [S0]^^0 *> XE P q g
  | FarI Pb g' P => fzB Pb ([S1] *> [S0]^^(N.to_nat g') *> lin3e52_even.fzV P 0inf)
  end.
Definition PinF (f : far) : Prop :=
  match f with
  | FarO P => (2 <= P)%nat
  | FarE P q g => (1 <= P)%nat /\ (2 <= q)%nat
  | FarI _ _ _ => False
  end.
Inductive swd : Type :=
| SwO (P : nat) (s c : N)
| SwE (P s c : nat) (Kp : list nat) (q sp np : nat) (U : list nat) (g : nat).
Definition swCfg (n : nat) (d : swd) : Q * tape :=
  match d with
  | SwO P s c => lin3e50_sweep.rden (FVO P, s, c) (Lpin n) 0inf
  | SwE P s c Kp q sp np U g =>
      cfgR (ls (Lpin n) (Kp ++ [O; np])) c (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf)
  end.
Definition swForm (d : swd) : Prop :=
  match d with
  | SwO P s c => (2 <= P)%nat /\ (1 <= s)%N /\ (s <= 2 * LpN P)%N
  | SwE P s c Kp q sp np U g =>
      (1 <= P)%nat /\ (s <= Lp P - 1)%nat /\ Forall (le 2%nat) Kp /\ (2 <= q)%nat /\ (sp <= 2 * Lp q)%nat /\
      Forall (fun x => (x <= 1)%nat) U /\ lin3e52_even.fwK Kp = enc (2%nat :: U ++ [1%nat]) /\ phiO q sp = 2%nat :: U ++ [0%nat] /\
      (3 * S s + c + lin3e51_blife.clO q sp = 2 + (3 * sp + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g))%nat
  end.
Definition Fb0of (n : nat) (a : N) : N := Z.to_N (Z.of_N a - cFS n).
Lemma Fb0of_eq n a : Fb0of n a = Z.to_N (Z.of_N a - cFS n).
Proof. reflexivity. Qed.
Definition DthAt (m : nat) (Fb1 : N) (irr : bool) (gd : nat) (R : side) : Q * tape :=
  if Nat.even m
  then DthO m Fb1 (if irr then 1 else 0) (if irr then kOf (seqL m) - 1 else kOf (seqL m)) gd R
  else DthE m Fb1 (if irr then 1 else 0) (if irr then kOf (seqL m) else S (kOf (seqL m))) gd R.
Definition FbStop (m : nat) (Fb1 : N) : N :=
  FbQ (lp (seqL m)) (lc (seqL m)) (KfL (lp (seqL m))) (S m + 2) (lgA (seqL m)) (lgB (seqL m)) 0 Fb1 (kOf (seqL m)).
Definition Lres (m : nat) (Fb1 : N) : side :=
  if Nat.even m then LOd (S m) (seqL m) Fb1 else LE (seqL m) (FbStop m Fb1).
Definition nnL (m : nat) : nat :=
  if Nat.even m then (kOf (seqL m) - i0K (S m + 2) - 1)%nat else (kOf (seqL m) - i0K (S m + 2))%nat.
Definition specL (m : nat) (Fb1 : N) : option (lin3e50_sweep.rst * N) :=
  if Nat.even m then specO (S m) (seqL m) Fb1 else specE (seqL m) (FbStop m Fb1).
Lemma Fin_farS f : PinF f -> exists X, lin3e25_body.Fin X /\ farS f = mk6 *> [S0]^^0 *> X.
Proof.
  destruct f as [P|P q g|Pb g' P]; cbn [PinF farS]; intro H; [| |contradiction].
  - exists (XO P). split; [apply Fin_XO|reflexivity].
  - exists (XE P q g). split; [apply Fin_XE|reflexivity].
Qed.
Lemma DthAt_Er m Fb1 gd R : Nat.even m = false -> DthAt m Fb1 false gd R = DthE m Fb1 0 (S (kOf (seqL m))) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Or m Fb1 gd R : Nat.even m = true -> DthAt m Fb1 false gd R = DthO m Fb1 0 (kOf (seqL m)) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Ei m Fb1 gd R : Nat.even m = false -> DthAt m Fb1 true gd R = DthE m Fb1 1 (kOf (seqL m)) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Oi m Fb1 gd R : Nat.even m = true -> DthAt m Fb1 true gd R = DthO m Fb1 1 (kOf (seqL m) - 1) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma evS_f n : Nat.even n = true -> Nat.even (S n) = false.
Proof. intro H. rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity. Qed.
Lemma evS_t n : Nat.even n = false -> Nat.even (S n) = true.
Proof. intro H. rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity. Qed.
End lin3e96_ind.

Module lin3e137_cnt.
Import lin3e78_old Znumtheory Zpow_facts lin3r_round lin3d26_debris lin3d27_death lin3e69_seq lin3e35_kap lin3e63_step lin3e72_ind lin3e69_stop
 lin3e16_res lin3e72_join lin3e96_ind lin3e91_chain.
Local Open Scope Z_scope.
Definition kL (m : nat) : nat := lin3e63_step.kOf (seqL m).
Lemma pow4_lin (n : nat) : 3 * Z.of_nat n + 1 <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_closed m :
  3 * (2 * Z.of_nat (kL m) + Z.of_nat m + (if Nat.even m then 4 else 5) - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _). assert (Hm : (1 <= S m)%nat) by lia.
  destruct (kOf_par (S m) (seqL m) Hm HN HL) as [Ko Ke].
  pose proof (lev_pa (S m) (seqL m) Hm HN HL) as Pa. pose proof (lev_a4 (S m) (seqL m) Hm HN HL) as A4.
  replace (m + 2)%nat with (S (S m)) by lia. unfold kL.
  destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E). specialize (Ko Ho). lia.
  - assert (He : Nat.even (S m) = true).
    { rewrite Nat.even_succ. unfold Nat.odd. rewrite E. reflexivity. }
    specialize (Ke He). lia.
Qed.
Lemma atom4 m : exists q, 4 ^ Z.of_nat (m + 2) - 1 = 3 * (4 * q + 1) /\ Z.of_nat m + 1 <= q.
Proof.
  assert (D : exists t, 4 ^ Z.of_nat (m + 1) - 1 = 3 * t).
  { induction m as [|m IH]; [exists 1; reflexivity|]. destruct IH as [t Et].
    exists (4 * t + 1). replace (S m + 1)%nat with (S (m + 1)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  destruct D as [t Et]. exists t.
  pose proof (pow4_lin (m + 1)) as B.
  replace (m + 2)%nat with (S (m + 1)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_form m : exists q r : Z, Z.of_nat m + 1 <= q /\ Z.of_nat m = 2 * r + (if Nat.even m then 0 else 1) /\ 0 <= r /\
  Z.of_nat (kL m) = 23 * (4 * q + 1) - r + (if Nat.even m then 4 else 3).
Proof.
  destruct (atom4 m) as (q & Eq & Hq). pose proof (kL_closed m) as K. rewrite Eq in K.
  exists q, (Z.of_nat (m / 2)).
  pose proof (Nat.div_mod_eq m 2) as DM.
  destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. assert (m mod 2 = 0)%nat by (rewrite Eh, Nat.mul_comm; apply Nat.Div0.mod_mul). lia.
  - assert (O : Nat.odd m = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh].
    assert (m mod 2 = 1)%nat by (rewrite Eh, Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add; reflexivity). lia.
Qed.
Lemma kL_ge m : (23 * m + 100 <= kL m)%nat.
Proof. destruct (kL_form m) as (q & r & Hq & Em & Hr & Ek). destruct (Nat.even m); lia. Qed.
Lemma Zeven_nat (n : nat) : Nat.even n = Z.even (Z.of_nat n).
Proof.
  destruct (Nat.even n) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h ->]. rewrite Nat2Z.inj_mul. symmetry. apply Z.even_spec. exists (Z.of_nat h). lia.
  - assert (O : Nat.odd n = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h ->]. symmetry.
    replace (Z.of_nat (2 * h + 1)) with (1 + 2 * Z.of_nat h) by lia.
    rewrite Z.even_add_mul_2. reflexivity.
Qed.
Definition hf (m : nat) : nat := ((m + 1) / 2)%nat.
Lemma hf_form m r : Z.of_nat m = 2 * r + (if Nat.even m then 0 else 1) -> Z.of_nat (hf m) = r + (if Nat.even m then 0 else 1).
Proof.
  intro E. unfold hf. pose proof (Nat.div_mod_eq (m + 1) 2) as DM. pose proof (Nat.mod_upper_bound (m + 1) 2 ltac:(lia)) as MB.
  destruct (Nat.even m); lia.
Qed.
Theorem kL_par m : Nat.even (kL m) = Nat.odd (hf m).
Proof.
  destruct (kL_form m) as (q & r & Hq & Em & Hr & Ek). pose proof (hf_form m r Em) as Eh.
  unfold Nat.odd. rewrite !Zeven_nat, Ek, Eh.
  destruct (Nat.even m).
  - replace (23 * (4 * q + 1) - r + 4) with ((27 - r) + 2 * (46 * q)) by lia. rewrite Z.even_add_mul_2.
    replace (27 - r) with ((r + 0) + 1 + 2 * (13 - r)) by lia. rewrite Z.even_add_mul_2.
    rewrite Z.even_add. cbn [Z.even]. destruct (Z.even (r + 0)); reflexivity.
  - replace (23 * (4 * q + 1) - r + 3) with ((26 - r) + 2 * (46 * q)) by lia. rewrite Z.even_add_mul_2.
    replace (26 - r) with ((r + 1) + 1 + 2 * (12 - r)) by lia. rewrite Z.even_add_mul_2.
    rewrite Z.even_add. cbn [Z.even]. destruct (Z.even (r + 1)); reflexivity.
Qed.
Definition cntA (m : nat) (irr : bool) : nat :=
  if Nat.even m then (if irr then kL m - 1 else kL m)%nat else (if irr then kL m else S (kL m)).
Definition cntF (m : nat) : nat := if Nat.even m then (kL m - 1)%nat else S (kL m).
Lemma kL_ev m : Nat.even m = true -> 3 * (2 * Z.of_nat (kL m) + Z.of_nat m + 4 - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof. intro E. pose proof (kL_closed m) as K. rewrite E in K. exact K. Qed.
Lemma kL_od m : Nat.even m = false -> 3 * (2 * Z.of_nat (kL m) + Z.of_nat m + 5 - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof. intro E. pose proof (kL_closed m) as K. rewrite E in K. exact K. Qed.
Lemma kL_num m (P c v : Z) : 4 ^ Z.of_nat (m + 2) = P -> (if Nat.even m then 4 else 5) = c ->
  3 * (2 * v + Z.of_nat m + c - 12) = 46 * (P - 1) -> Z.of_nat (kL m) = v.
Proof.
  intros EP Ec Ev. pose proof (kL_closed m) as K. rewrite EP, Ec in K. revert K. generalize (Z.of_nat (kL m)). intros x K. lia.
Qed.
Lemma kL_vals : Z.of_nat (kL 0) = 119 /\ Z.of_nat (kL 1) = 486 /\ Z.of_nat (kL 2) = 1958 /\ Z.of_nat (kL 3) = 7845 /\
  Z.of_nat (kL 4) = 31397 /\ Z.of_nat (kL 5) = 125604 /\ Z.of_nat (kL 6) = 502436 /\ Z.of_nat (kL 7) = 2009763.
Proof.
  split; [exact (kL_num 0 16 4 119 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 1 64 5 486 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 2 256 4 1958 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 3 1024 5 7845 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 4 4096 4 31397 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 5 16384 5 125604 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 6 65536 4 502436 eq_refl eq_refl eq_refl)|exact (kL_num 7 262144 5 2009763 eq_refl eq_refl eq_refl)].
Qed.
Lemma cntF_Z m : Z.of_nat (cntF m) = Z.of_nat (kL m) + (if Nat.even m then -1 else 1).
Proof. pose proof (kL_ge m) as G. unfold cntF. destruct (Nat.even m); lia. Qed.
Lemma cntF_vals : Z.of_nat (cntF 1) = 487 /\ Z.of_nat (cntF 2) = 1957 /\ Z.of_nat (cntF 3) = 7846 /\ Z.of_nat (cntF 4) = 31396 /\
  Z.of_nat (cntF 5) = 125605 /\ Z.of_nat (cntF 6) = 502435 /\ Z.of_nat (cntF 7) = 2009764.
Proof.
  destruct kL_vals as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  rewrite !cntF_Z, H1, H2, H3, H4, H5, H6, H7. repeat split; reflexivity.
Qed.
End lin3e137_cnt.

Module lin3e196_spill.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d26_debris lin3d27_death lin3d31_death lin3e13_turn
 lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round
 lin3e22_aend lin3e26_step lin3e35_cst lin3e82_word lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3s7_blk.
Local Open Scope nat_scope.
Definition costE q (x:Z) :=
  (x + 2*Z.of_nat q + Z.of_N (lin3r20_round.gB q 0) + Z.of_nat (cOv q))%Z.
Definition sent q (x:Z) W n :=
  (x + 2*Z.of_nat q + Z.of_N (cellsW W) + Z.of_nat n)%Z.
Lemma spend q a : a < Lp q ->
 Z.of_nat (usedF (FE q tE) a a + cOv q) = costE q (Ew (blk q a)).
Proof.
  intro H. pose proof (psiE_life q (N.of_nat a) ltac:(rewrite LpN_eq; lia)) as L.
  rewrite usedFN_eq, blkN_eq, Ew_Ev in L. unfold costE. lia.
Qed.
Theorem spill q W G l K n r :
  length W = q -> 1 <= q ->
  (12*Z.of_nat q <= Ew W)%Z ->
  (2 * Ew W + 16 * Z.of_nat q + 4 <= Z.of_nat G)%Z ->
  exists u g, Z.of_nat u = sent q (Ew W) W n /\
    Z.of_nat g = (Z.of_nat G - costE q (Ew W))%Z /\
    cfgR (ls l K) n (chX W) ([S0]^^G *> r) -[tm]->+
    CHr l K (repeat Tp (S (3+u))) (WOv q *> [S0]^^g *> r).
Proof.
  intros L Q E B.
  assert (H : Rep (KE, [],q,(Ew W-Z.of_nat G)%Z) W (N.of_nat G)).
  { split; [intro P; rewrite P in L; cbn in L; lia|].
    split; [exact L|]. split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
  destruct (canon_gap _ _ _ _ _ _ H ltac:(cbn [hv]; lia) ltac:(lia))
     as (w & c & O & I & M & V & C & R).
  cbn [hv] in V. rewrite !Nat2N.id in R.
  destruct (can_blk w q O M I) as (a & A & _ & D & T).
  pose proof (lin3e35_cst.cellsW_le w) as U. rewrite M in U.
  pose proof (usedF_le4 (FE q tE) a (or_introl eq_refl) ltac:(cbn [maxS]; lia) a (le_n _)) as J.
  pose proof (proj1 (cOv_spec q)) as F.
  assert (G0 : c + (usedF (FE q tE) a a + cOv q) <= G) by lia.
  set (g := G - (c + (usedF (FE q tE) a a + cOv q))).
  destruct (R (ls l K) n r) as (t & Y & X).
  rewrite !cl_P in X by (try discriminate; reflexivity).
  rewrite L, M in X. exists (3*a+t), g.
  split; [unfold sent; lia|]. split.
  - pose proof (spend q a D) as P. rewrite <- A in P. unfold g, costE in *. lia.
  - eapply evstep_progress_trans; [exact Y|].
    rewrite A. replace (G-c) with (usedF (FE q tE) a a + cOv q + g) by (unfold g; lia).
    exact (bc_ovf_x q a l K t g r D).
Qed.
Definition token ka i := fst (lin3e78_old.chk ka i).
Definition bridgeGap ka i :=
  (sent (PbK ka) (strength ka i) (fresh ka i) (3 + token ka i) - 1)%Z.
Definition farGap ka i :=
  (6 * Z.of_nat (Lp (P0K ka)) - 4 - costE (PbK ka) (strength ka i))%Z.
Theorem first_overflow ka i l K r :
  3 <= ka -> i <= i0K ka ->
  exists u g, Z.of_nat u = (bridgeGap ka i + 1)%Z /\ Z.of_nat g = farGap ka i /\
  atFirst ka i (ls l K) r -[tm]->+
    CHr l K (repeat Tp (S (3+u)))
      (WOv (PbK ka) *> [S0]^^g *> trainD (P0K ka - 1) r).
Proof.
  intros H I. destruct (fresh_E ka i H I) as [L E].
  destruct (fresh_bounds ka i H I) as [A B].
  destruct (spill (PbK ka) (fresh ka i) (6*Lp (P0K ka)-4) l K
    (3+token ka i) (trainD (P0K ka - 1) r) L ltac:(unfold PbK; lia)
    ltac:(lia) ltac:(lia)) as (u & g & U & G & R).
  exists u,g. split; [unfold bridgeGap; rewrite E in U; lia|].
  split; [unfold farGap; rewrite E in G; lia|exact R].
Qed.
Definition second ka i l r :=
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
  ([S0]^^(Z.to_nat (bridgeGap ka i)) *> WOv (PbK ka) *>
   [S0]^^(Z.to_nat (farGap ka i)) *> trainD (P0K ka - 1) r).
Theorem two_chunks ka i l r : 3 <= ka -> i <= i0K ka ->
 CHr (resN l [lin3e78_old.chk ka i; lin3e78_old.chk ka (S i)])
   (dstk (Mdeath (P0K ka) 2)) (repeat Tp 7) r -[tm]->+ second ka i l r /\
 (0 <= bridgeGap ka i /\ 0 <= farGap ka i)%Z.
Proof.
  intros H I.
  destruct (first_overflow ka i (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i)))) r H I)
     as (u & g & U & G & R).
  assert (P : 1 <= u).
  { unfold bridgeGap, sent in U. pose proof (fresh_bounds ka i H I). lia. }
  split; [|lia].
  eapply progress_trans; [apply (open_chunk ka i)|].
  eapply progress_trans; [exact R|].
  eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+u))) _
      (Forall_nil _) eq_refl)|].
  change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
  replace (3+u) with (4+Z.to_nat (bridgeGap ka i)) by lia.
  rewrite lin3t_lang.zeros_split. unfold second.
  replace (Z.to_nat (farGap ka i)) with g by lia. apply thaw. apply birth.
Qed.
Definition pairAt m (irr:bool) L gd R :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  second ka i (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))))
    (DdE *> [S0]^^gd *> R).
End lin3e196_spill.
