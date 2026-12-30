(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand
 d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e1b_to_e1b_sim8 e22_aend_to_aend
 e22_to_e57_ev e29_to_e55_aoff e31_cert_to_cert e4_to_s17_fast e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e55_off.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e29_first.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk
 lin3r20_round lin3r20_jumpc lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e29_stop lin3e29_pass.
Local Open Scope N_scope.
Definition EvES (p : nat) (T0 : Z) : Z := ((65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T0 - 76) / 15)%Z.
End lin3e29_first.

Module lin3e29_chain.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_train lin3d28_dd lin3d31_child lin3s7_blk lin3e17_abs
 lin3e17_val lin3e19_can lin3e19_cert lin3e13_turn lin3e21_chk lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e25_stop
 lin3e29_stop lin3e29_first lin3r14_win lin3e9_unit lin3e0_fastphi lin3e55_off lin3e55_aoff lin3e22_climb lin3e22_aend lin3e17_law lin3e15_psi.
Local Open Scope N_scope.
Definition TsZ (p : nat) (K : lev) (G : N) : Z := (EvF K + 4 ^ Z.of_nat (S (S p)) - Z.of_N G)%Z.
Definition stopB (p k0 jw1 : nat) (K : lev) (G g : N) : bool :=
  markerB (S p) p k0 jw1 (TsZ p K G) G g.
Lemma p4_Z a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Definition stopCount p G :=
  (2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + 4 + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)))%Z.
(* The first marker switches the head. Its leading unit reappears
   in the climb relation on the left of the equality. *)
Theorem stopB_ok p k0 jw1 K G g : stopB p k0 jw1 K G g = true -> kOK p K = true ->
  freshE (S p) p G g (2 * p + 5)%nat (EvES p (TsZ p K G + 2)) (stopCount p G).
Proof.
  intros H HK. destruct (kOK_ok p K HK) as [EE _]. set (T := TsZ p K G) in *.
  destruct (marked (S p) p k0 jw1 false T G g
    ltac:(rewrite Kc_tf, p4_Z; unfold T,TsZ; rewrite EE; reflexivity) H) as [P End].
  replace (S (S p) + p + 3)%nat with (2*p+5)%nat in End by (clear;lia).
  change (Z.of_nat (hdd false)) with 1%Z in End.
  set (T' := (4 * T - Z.of_N (6 * LpN p - 6))%Z) in *.
  pose proof (six_LpN p) as E6. pose proof (LpN_ge5 p P) as HL.
  assert (Value : EvEo p (S (S p)) 1 T' = EvES p (T + 2)).
  { unfold EvEo, EvES, T'. f_equal. clearbody T. clear - E6 HL.
    replace (Z.of_nat (S (S p) + p - 2)) with (2 * Z.of_nat p)%Z by lia.
    rewrite Z.pow_mul_r by lia. change (4 ^ 2)%Z with 16%Z.
    replace (Z.of_N (6 * LpN p - 6)) with (8 * 4 ^ Z.of_nat p - 8)%Z.
    - rewrite (p16 p). ring.
    - rewrite pow4_S in E6. rewrite <- p4_Z. clear - E6 HL. lia. }
  rewrite Value in End. exact End.
Qed.
Definition YsZ (p : nat) (K : lev) (G g : N) : Z := (EvES p (TsZ p K G + 2) - (Z.of_N g - 4))%Z.
Definition passB1 (p j : nat) (K : lev) (G g : N) : bool :=
  passWindow (2 * p + 5) j (YsZ p K G g) g.
Definition wJs (p : nat) (K : lev) (G g : N) : list ps := lowW (Z.to_N (YsZ p K G g)) (2 * p + 5).
Definition cntWord (p : nat) (G g : N) (w : list ps) : Z :=
  (2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N g + 10
   - Z.of_N (cellsW w))%Z.
Definition cntZ (p : nat) (K : lev) (G g : N) : Z := cntWord p G g (wJs p K G g).
Definition firstToks (p : nat) (K : lev) (G g : N) : list nat :=
  match stk (dg (wJs p K G g)) with
  | s :: K' => lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; Z.to_nat (cntZ p K G g)]
  | [] => []
  end.
Theorem stop_first p k0 jw1 jp K G g l R : (1 <= p)%nat ->
  stopB p k0 jw1 K G g = true -> kOK p K = true -> passB1 p jp K G g = true -> debB (2 * p + 3) = true ->
  cfgR l 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
       (Dd *> [S0]^^(N.to_nat g) *> WOv (2 * p + 4) *> [S0]^^(debc (2 * p + 3)) *> R))
  -[tm]->+
  cfgR (ls l (firstToks p K G g)) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) R.
Proof.
  intros Hp HS HK HPa Hdeb.
  replace (2*p+4)%nat with (S (2*p+3)) by lia.
  destruct (registerE_pass (2*p+5)%nat g (EvES p (TsZ p K G + 2)) (stopCount p G) jp (2*p+3)%nat l R _ ltac:(lia) ltac:(lia)
    Hdeb HPa (stopB_ok _ _ _ _ _ _ HS HK l _)) as (s & K' & cnt & Es & Ec & Run).
  fold (YsZ p K G g) in Es, Ec. fold (wJs p K G g) in Es, Ec.
  unfold firstToks. rewrite Es.
  replace (Z.to_nat (cntZ p K G g)) with cnt by (unfold cntZ, cntWord, stopCount in *; clear - Ec; lia).
  exact Run.
Qed.
Definition gapZ p c K kap gA0 gB0 Fb0 (d : nat) : Z :=
  gK p K (xqN kap d) (FbQ p c K kap gA0 gB0 0 Fb0 d).
End lin3e29_chain.

Module lin3e56_memo.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d1_sim6 lin3d24_leftend
 lin3d38_level0 lin3s3_ret lin3e23_body lin3e23_seq lin3e25_body.
Lemma ge2_ok Tk : forallb (N.leb 2) Tk = true -> Forall (le 2) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; cbn [forallb map]; intro H; [constructor|].
  apply andb_prop in H as [H1 H2]. apply N.leb_le in H1. constructor; [lia|exact (IH H2)].
Qed.
Definition lmL (Tk : list N) : list run := (S0, 2%N) :: (S1, 2%N) :: stackN Tk ++ KAR.
Definition DgF (P : nat) : list nat := lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2).
Definition memW (P : nat) : list run := rle_cells (S0 :: flat (enc (DgF P)) ++ tc t1).
Lemma retV_den Tk : forall V r, den (retV Tk V) r = retS (map N.to_nat Tk) (den V r).
Proof. exact (retV_image Tk). Qed.
Definition seedInput (Tk : list N) (gap : N) :=
  let RR := retV KA_head (retV Tk [(S0,gap)]) in
  lm_out [] 156 lin3w_episodes.XP t1 ((S0,(tB-220)%N)::pushm S1 3 RR).
Lemma seed_input Tk gap r :
  denoteF (seedInput Tk gap) r =
  Barr0 (retS (map N.to_nat Tk) ([S0]^^(N.to_nat gap) *> r)).
Proof.
  unfold seedInput, Barr0. rewrite lm_out_denF. cbn [den]. rewrite pushm_den, !retV_image. reflexivity.
Qed.
Lemma member_frame P Tk T r : lin3s2_train.memOK P (DgF P) = true ->
  denoteF (C, lmL Tk, S1, memW P ++ T) r =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den T r).
Proof.
  intro H. change (denoteF (C, lmL Tk, S1, memW P ++ T) r) with
    (denoteF (lm_out (stackN Tk ++ KAR) 2 (enc (DgF P)) t1 T) r).
  rewrite lm_out_denF, stackN_den, KAR_den, ls_app3.
  destruct (lin3s2_train.memOK_eq _ _ H) as [_ ->]. reflexivity.
Qed.
Lemma member_end P Tk T : lin3s2_train.memOK P (DgF P) = true ->
  denote (C, lmL Tk, S1, memW P ++ T) =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den T 0inf).
Proof. exact (member_frame P Tk T 0inf). Qed.

Lemma run_seed p steps start finish gap rest suffix :
  lin3s2_train.memOK p (DgF p) = true ->
  sim6 steps (seedInput start gap) = Some (C, lmL finish, S1, memW p ++ suffix ++ [(S0,rest)]) ->
  forall G X, (gap <= G)%N ->
  Barr0 (retS (map N.to_nat start) ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (map N.to_nat finish ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> den (suffix ++ (S0, (rest + (G - gap))%N) :: X) 0inf).
Proof.
  intros HM HW G X HG.
  pose proof (sim6_sound _ _ _ ([S0]^^(N.to_nat (G - gap)) *> den X 0inf) HW) as R.
  rewrite seed_input, (member_frame _ _ _ _ HM), den_app in R. cbn [den] in R.
  rewrite !app_lpow_add in R.
  replace (N.to_nat gap + N.to_nat (G - gap)) with (N.to_nat G) in R by lia.
  rewrite den_app. cbn [den]. rewrite N2Nat.inj_add. exact R.
Qed.
Section Chk.
Variables (p : nat) (c : cst) (gA0 gB0 NA : Z) (TkA TkB : list N) (gSB gSA : N) (stepsB stepsA : nat).
Local Notation KAc := (map N.to_nat TkA).
Local Notation KBc := (map N.to_nat TkB).
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition MemoSt : Prop :=
  Forall (le 2) KAc /\ Forall (le 2) KBc /\
  MemoAf p KAc KBc gAn (Z.to_nat NA) /\
  (forall NB, MemoBf p KAc KBc gAn gBn NB) /\
  (forall NB0, N.to_nat gSB <= NB0 -> MemoB0f p KAc KBc gAn gBn NB0).
Theorem seed_runs :
  forallb (N.leb 2) TkA = true -> forallb (N.leb 2) TkB = true ->
  1 <= p -> (0 <= gA0)%Z -> (0 <= gB0)%Z -> cstOK p c = true ->
  (1 <= Z.of_N gSB)%Z -> (WA p - cCA c - 3 * zA p c gA0 gB0 0 = Z.of_N gSB)%Z ->
  (gB0 <= Z.of_N gSB)%Z -> (Z.of_N gSA <= NA)%Z ->
  lin3s2_train.memOK p (DgF p) = true -> lin3s2_train.memOK (S p) (DgF (S p)) = true ->
  sim6 stepsB (seedInput TkA gSB) =
    Some (C, lmL TkB, S1, memW p ++ [(S0, Z.to_N gB0)]) ->
  sim6 stepsA (seedInput TkB gSA) =
    Some (C, lmL TkA, S1, memW (S p) ++ [(S0, Z.to_N gA0); (S1, 6%N); (S0, gSA)]) ->
  MemoSt.
Proof.
  intros HTA HTB Hp HA HB HC Positive Size Bound Room MB MA B A.
  pose proof (run_seed p stepsB TkA TkB gSB (Z.to_N gB0) [] MB B) as RB.
  pose proof (run_seed (S p) stepsA TkB TkA gSA gSA [(S0, Z.to_N gA0); (S1, 6%N)] MA A) as RA.
  assert (EB : N.to_nat gSB = S (mA p gAn gBn 0)).
  { pose proof (mA0_eq p c gA0 gB0 Hp HA HB HC ltac:(lia)). lia. }
  assert (EgB : N.to_nat (Z.to_N gB0) = gBn) by lia.
  assert (EgA : N.to_nat (Z.to_N gA0) = gAn) by lia.
  assert (HBle : (Z.to_N gB0 <= gSB)%N) by lia.
  unfold MemoSt.
  split; [apply ge2_ok; assumption|]. split; [apply ge2_ok; assumption|].
  split; [|split].
  - apply (memoAf_of p KAc KBc gAn gSA (Z.to_N gA0)); [|exact EgA|lia].
    intros G X HG. specialize (RA G X HG).
    replace (gSA + (G - gSA))%N with G in RA by lia. exact RA.
  - intro NB. exact (memoBf_of p KAc KBc gAn gBn gSB (Z.to_N gB0) RB EB EgB NB).
  - intros NB0 Hn0. exact (memoB0f_of p KAc KBc gAn gBn gSB (Z.to_N gB0) RB EB EgB HBle NB0 Hn0).
Qed.
End Chk.
Record Lv := mkLv { lp : nat; lc : cst; lgA : Z; lgB : Z; lNA : Z; lTkA : list N; lTkB : list N; lgSB : N; lgSA : N }.
Definition lvSt (l : Lv) : Prop := MemoSt (lp l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l).
End lin3e56_memo.

Module lin3e29_memo.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend
 lin3d38_level0 lin3m2_ahalf lin3e23_body lin3e23_end lin3e25_body.
Section Memo.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation SA := (SA p KAc gA0 gB0).
Local Notation gd := (gd p).
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0 NB.
Definition StopCfg (k : nat) (Gs Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (dstk (map mA (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat Gs) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Definition StopOvf (Gs g : N) (a : Z) (g' : nat) : Prop := forall l K rr, exists rho nE,
  (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
  cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat Gs) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE)))) (WOv (2 * p + 5) *> [S0]^^g' *> rr).
Section Static.
Variables (k : nat) (Gs : N).
Hypothesis HSt : forall Fb R, SA (S k) Fb R -[tm]->* StopCfg (S k) Gs Fb R.
Hypothesis HBa : forall i, i < k -> mOK p (eB i) (HB i).
Hypothesis HNA : NA <= HA 0.
Theorem static_half Fb R (a : Z) g' : Fin R -> StopOvf Gs Fb a g' ->
  let h := Z.to_nat (a - 2) in
  mOK p (eB k) h -> (Kd p <= stepm p (eB k) h)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h]) ->
  SA (S k) Fb R -[tm]->* SA (S k) (Z.to_N (stepm p (eB k) h - Kd p)) (WOv (2 * p + 5) *> [S0]^^g' *> R).
Proof using Hp HKA HKB MA MB HSt HBa HNA.
  intros HR HO h HBs HKd HNB.
  set (X := WOv (2 * p + 5) *> [S0]^^g' *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  eapply evstep_trans; [exact (HSt Fb R)|]. unfold StopCfg.
  destruct (HO 0inf (dstk (map mA (seq 0 (S k))) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  assert (En : 3 + (3 * rho + nE) = h) by (unfold h; lia).
  rewrite En in W2. fold X in W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 k)) h X HKA) as W3.
  change (mA 0 :: map mA (seq 1 k)) with (map mA (seq 0 (S k))) in W3.
  rewrite (seq_map_shift mA k), map_map in W3. change (fun i => S (mA (S i))) with HB in W3.
  eapply evstep_trans; [apply progress_evstep; exact W2|].
  eapply evstep_trans; [apply progress_evstep; exact W3|].
  exact (bhalfF p Hp KAc KBc gA0 gB0 NA NB HKB MA MB k h X HX HBa HBs HKd HNB HNA).
Qed.
Theorem memo_prefix (m' G : nat) X (a : Z) g' : Fin X ->
  let h1 := S m' in
  let X1 := mk6 *> [S0]^^G *> X in
  let Fb1 := Z.to_N (stepm p (eB k) h1 - Kd p) in
  let h2 := Z.to_nat (a - 2) in
  let Fb2 := Z.to_N (stepm p (eB k) h2 - Kd p) in
  mOK p (eB k) h1 -> (Kd p <= stepm p (eB k) h1)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h1]) ->
  StopOvf Gs Fb1 a g' ->
  mOK p (eB k) h2 -> (Kd p <= stepm p (eB k) h2)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h2]) ->
  Barr0 (retS (dstk (map mA (seq 0 (S k)) ++ [m']) ++ KAc) ([S0]^^G *> X)) -[tm]->*
  StopCfg (S k) Gs Fb2 (WOv (2 * p + 5) *> [S0]^^g' *> X1).
Proof using Hp HKA HKB MA MB HSt HBa HNA.
  intros HX h1 X1 Fb1 h2 Fb2 HB1 HK1 HN1 HO HB2 HK2 HN2.
  assert (HX1 : Fin X1) by (apply (Fin_app mk6), Fin_pow, HX).
  assert (E0 : retS (dstk (map mA (seq 0 (S k)) ++ [m']) ++ KAc) ([S0]^^G *> X) =
               retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h1]) X1)).
  { rewrite retS_app. change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app].
    rewrite lin3d26_walk.returned_dstk, map_app, (seq_map_shift mA k), !map_map.
    change (fun i => S (mA (S i))) with HB. reflexivity. }
  rewrite E0.
  eapply evstep_trans; [exact (bhalfF p Hp KAc KBc gA0 gB0 NA NB HKB MA MB k h1 X1 HX1 HBa HB1 HK1 HN1 HNA)|].
  eapply evstep_trans; [exact (static_half Fb1 X1 a g' HX1 HO HB2 HK2 HN2)|].
  apply HSt.
Qed.
End Static.
End Memo.
End lin3e29_memo.

Module lin3e29_m3.
Import lin3r_rules lin3r_round lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3s7_blk
 lin3r20_round lin3e17_law lin3m2_ahalf lin3e22_aend lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e25_stop
 lin3e29_first lin3e29_chain lin3e29_memo.
Local Open Scope Z_scope.
Definition lifeSZ (p : nat) (K : lev) (G : N) : Z :=
  EvES p (TsZ p K G + 2) + 2 * Z.of_nat (2 * p + 5) + Z.of_N (cellsW (blkFast (2 * p + 5) 0)).
Definition roomB (p : nat) (K : lev) (G g : N) : bool :=
  lifeSZ p K G + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 <=? Z.of_N g.
Definition aSZ (p : nat) (K : lev) (G : N) : Z :=
  EvES p (TsZ p K G + 2) + 2 * Z.of_nat (2 * p + 5) + 2 + Z.of_N (cwF K) + Z.of_N G
  + Z.of_N (6 * LpN p + qKv K) + 16.
Definition gSZ (p : nat) (K : lev) (G g : N) : Z :=
  Z.of_N g - 4 - lifeSZ p K G - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)).
Lemma kOK_more p K : (1 <= p)%nat -> kOK p K = true -> cellsW (wFresh (S p)) = cwF K /\ qK (p - 1) = qKv K.
Proof.
  intro Hp. unfold kOK. cbv zeta. rewrite !blkFast_eq, lin3e0_fastphi.LpF_eq. fold (wFresh (S p)).
  intro H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply N.eqb_eq in H2. apply Z.eqb_eq in H3. split; [exact H2|].
  pose proof (qK_closed (p - 1)) as E. destruct p as [|p]; [lia|].
  replace (S p - 1)%nat with p in * by lia. lia.
Qed.
Theorem stopovf_fresh p k0 jw1 K G g : (1 <= p)%nat ->
  stopB p k0 jw1 K G g = true -> kOK p K = true -> roomB p K G g = true ->
  StopOvf p G g (aSZ p K G) (Z.to_nat (gSZ p K G g)).
Proof.
  intros Hp HS HK HR l Kl rr.
  destruct (kOK_more p K Hp HK) as [Ecw Eq].
  unfold roomB,lifeSZ in HR. apply Z.leb_le in HR.
  rewrite blkFast_eq, lin3m3_ovf.cOvN_eq in HR. fold (gB (2 * p + 5) 0) in HR.
  destruct (registerE_ovf _ _ _ _ _ _ _ _ (stopB_ok _ _ _ _ _ _ HS HK (ls l Kl) rr) HR)
    as (rho & n & A & Run).
  exists rho,n. split.
  - rewrite A. unfold stopCount,aSZ. rewrite Ecw, (absQ_G p _ Hp), Eq.
    pose proof (lin3e9_unit.LpN_ge5 p Hp). lia.
  - unfold gSZ, lifeSZ. rewrite blkFast_eq, lin3m3_ovf.cOvN_eq. exact Run.
Qed.
Section Step.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 NA NB : Z) (k : nat).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis Haff : affineTo p c gA0 gB0 (S k).
Hypothesis Hk1 : (1 <= k)%nat.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation zb := (zB p c gA0 gB0 k).
Notation Gs := (Z.to_N (cUA c + zA p c gA0 gB0 (S k))).
Definition eEnd (h : Z) : Z := 4 * zb + (h - WB p) + cCB c.
Definition FbE (h : Z) : N := Z.to_N (eEnd h - cKd c).
Definition endB (h : Z) : bool := (0 <=? h) && (0 <=? eEnd h + cUB c) && (cKd c <=? eEnd h).
Definition prefB (k0 jw1 : nat) (tp : N) : bool :=
  let h1 := Z.of_N tp - 2 in
  let Fb1 := FbE h1 in
  let h2 := aSZ p K Gs - 2 in
  (3 <=? tp)%N && endB h1 && endB h2 &&
  (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) &&
  stopB p k0 jw1 K Gs Fb1 && roomB p K Gs Fb1.
Lemma end_ok (h : nat) : endB (Z.of_nat h) = true ->
  mOK p (eB p gAn gBn k) h /\ (Kd p <= stepm p (eB p gAn gBn k) h)%Z /\
  stepm p (eB p gAn gBn k) h - Kd p = eEnd (Z.of_nat h) - cKd c.
Proof using Hp HgA HgB HC Haff Hk1.
  unfold endB. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC (S k) Haff) as HZ.
  destruct (HZ k ltac:(lia)) as [_ EBk].
  destruct (affOK_ok p c gA0 gB0 k (Haff k ltac:(lia))) as (_ & (B1 & B2 & B3 & _) & _).
  assert (ES : stepm p (eB p gAn gBn k) h = eEnd (Z.of_nat h)).
  { rewrite stepm_eq, EBk, ECB. unfold muZ, eEnd, WB. reflexivity. }
  split; [|split; [rewrite ES, EKd; assumption | rewrite ES, EKd; reflexivity]].
  unfold mOK. rewrite ES, EBk, ETB, EUB. repeat split; assumption.
Qed.
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn (Z.to_nat NB).
Theorem memo_step k0 jw1 (tp : N) (G : nat) X : prefB k0 jw1 tp = true -> Fin X ->
  let h2 := aSZ p K Gs - 2 in
  Barr0 (retS ([2%nat; N.to_nat tp] ++ dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X)) -[tm]->*
  StopCfg p KAc gAn gBn (S k) Gs (FbE h2)
    (WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2)))) *> mk6 *> [S0]^^G *> X).
Proof using All.
  intros HB HX h2. unfold prefB in HB. cbv zeta in HB. fold h2 in HB.
  repeat (apply andb_prop in HB as [HB ?]).
  match goal with H : (3 <=? tp)%N = true |- _ => apply N.leb_le in H; rename H into Htp end.
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  destruct (affine_runs p c gA0 gB0 Hp HgA HgB HC (S k) ltac:(lia) Haff) as (_ & Br & EHA0 & EHB0).
  set (m' := (N.to_nat tp - 3)%nat).
  assert (Etp : N.to_nat tp = (3 + m')%nat) by (unfold m'; lia).
  assert (Eh1 : Z.of_nat (S m') = Z.of_N tp - 2) by (unfold m'; lia).
  assert (HBa : forall i, (i < k)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)).
  { intros i Hi. apply Br. lia. }
  assert (HNA : (Z.to_nat NA <= HA p gAn gBn 0)%nat) by lia.
  assert (Ehd : forall h, hd O (map (HB p gAn gBn) (seq 0 k) ++ [h]) = HB p gAn gBn 0).
  { intro h. destruct k as [|k']; [lia|]. reflexivity. }
  match goal with H : endB (Z.of_N tp - 2) = true |- _ => rename H into He1 end.
  match goal with H : endB h2 = true |- _ => rename H into He2 end.
  rewrite <- Eh1 in He1. destruct (end_ok (S m') He1) as (M1 & K1 & F1).
  assert (Hh2 : 0 <= h2) by (unfold endB in He2; repeat (apply andb_prop in He2 as [He2 ?]); apply Z.leb_le in He2; exact He2).
  rewrite <- (Z2Nat.id h2 Hh2) in He2. destruct (end_ok (Z.to_nat h2) He2) as (M2 & K2 & F2).
  rewrite (Z2Nat.id h2 Hh2) in F2. rewrite Eh1 in F1.
  assert (HSt : forall Fb R, SA p KAc gAn gBn (S k) Fb R -[tm]->* StopCfg p KAc gAn gBn (S k) Gs Fb R).
  { intros Fb R. unfold StopCfg. rewrite Z_N_nat. exact (stop_ok p c gA0 gB0 KAc (S k) Fb R Hp HgA HgB HC Haff). }
  assert (HO : StopOvf p Gs (FbE (Z.of_N tp - 2)) (aSZ p K Gs) (Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2))))).
  { apply (stopovf_fresh p k0 jw1); assumption. }
  pose proof (memo_prefix p Hp KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB MA MB k Gs HSt HBa HNA
                m' G X (aSZ p K Gs) (Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2)))) HX) as W.
  cbv zeta in W. fold h2 in W. rewrite !Ehd, F1, F2 in W.
  unfold FbE in HO |- *.
  rewrite Etp.
  replace ([2%nat; (3 + m')%nat] ++ dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc)
    with (dstk (map (mA p gAn gBn) (seq 0 (S k)) ++ [m']) ++ KAc) by (rewrite dstk_snoc', <- app_assoc; reflexivity).
  apply W; try assumption; (clear - EHB0 H2;lia).
Qed.
End Step.
End lin3e29_m3.

Module lin3e65_child.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late lin3d18_lock lin3m3_child lin3e16_child lin3r13_psi.
Local Open Scope Z_scope.
Lemma cO_dsum P s : cO P (N.of_nat s) = Z.of_nat (dsum (phiO P s)) + 3 * Z.of_nat (2 * P + 3).
Proof. unfold cO. rewrite lin3d23_casc.phiON_eq, rl_enc, len_phiO. lia. Qed.
Lemma UO_psi P s : (s <= 2 * Lp P)%nat -> UO P t1 s = psi (FO P tE) (N.of_nat s) + cO P 0.
Proof.
  intro Hs. rewrite (UO_formula P s Hs), psiO_cells, (cO_dsum P s).
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
Lemma Vreg_cO P n s : (s <= 2 * Lp P)%nat -> Vreg P n s = Z.of_nat n + 3 * Z.of_nat s + 5 + cO P 0.
Proof.
  intro Hs. rewrite <- (Vreg_jump P n s 0 ltac:(lia) Hs). unfold Vreg.
  rewrite (UO_formula P 0 ltac:(lia)), cellsF_FO_dsum.
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
Lemma Vreg_UO P n s : (s <= 2 * Lp P)%nat -> Vreg P n s - UO P t1 s = Z.of_nat n + cO P (N.of_nat s) + 5.
Proof. intro Hs. rewrite (Vreg_cO P n s Hs), (UO_psi P s Hs), psiO_cells. lia. Qed.
Definition UcR (P : nat) (Y : Z) (uf : Z) : Z :=
  22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 127 - 30 * FF P * Y - 15 * (uf - 4).
Theorem child_UV P rho gbc ct P' s' uf inc c (n : nat) : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (s' <= 2 * LpN P')%N ->
  P' = (2 * P + 3)%nat /\
  15 * (UO P' t1 (N.to_nat s') - cO P' 0) = UcR P (psi (FE (S P) tE) rho - Z.of_N gbc) (Z.of_nat uf) /\
  3 * (Vreg P' (N.to_nat inc + n) (N.to_nat s') - UO P' t1 (N.to_nat s') - Z.of_nat n - 5) =
    3 * cE (S P) rho + 3 * Z.of_N gbc + 2 * FF P + 12 * Z.of_nat P + 43 + 3 * Z.of_nat uf.
Proof.
  intros Hc Hs.
  destruct (child_value P rho gbc ct P' s' uf inc c Hc Hs) as (E1 & E2 & E3).
  assert (Hs' : (N.to_nat s' <= 2 * Lp P')%nat) by (rewrite LpN_eq in Hs; lia).
  split; [exact E1|]. split.
  - rewrite (UO_psi P' _ Hs'), N2Nat.id. unfold UcR. lia.
  - rewrite (Vreg_UO P' _ _ Hs'), N2Nat.id. lia.
Qed.
Local Open Scope N_scope.
End lin3e65_child.

Module lin3e29_p4.
Import lin3e22_chk lin3e29_first lin3e29_chain.
Local Open Scope N_scope.
Definition YgZ (p : nat) (K : lev) (G g : N) (gc : nat) : Z :=
  (EvES p (TsZ p K G + 2) - (Z.of_N g - 4) + Z.of_nat gc)%Z.
End lin3e29_p4.

Module lin3e65_tp.
Import lin3d25_comp lin3d27_death lin3e16_child lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e29_p4 lin3e65_child.
Local Open Scope Z_scope.
Section TP.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 : Z) (k : nat).
Definition GsL : N := Z.to_N (cUA c + zA p c gA0 gB0 (S k)).
Definition Fb2L : N := FbE p c gA0 gB0 k (aSZ p K GsL - 2).
Definition YgL : Z := YgZ p K GsL Fb2L 2.
End TP.
End lin3e65_tp.

Module lin3e67_pre.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3d25_comp lin3d25_train lin3d26_debris
 lin3d27_death lin3d28_dd lin3d38_level0 lin3m3_child lin3e13_turn lin3e16_child lin3e19_cert lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_word
 lin3e17_abs lin3e17_val lin3e17_ddj lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e19_land lin3e29_stop lin3e29_pass
 lin3e29_first lin3e29_chain lin3e29_memo lin3e29_m3 lin3e29_p4 lin3e31_cert lin3e65_child lin3e65_tp.
Local Open Scope Z_scope.
Lemma cE_cellsW Pe wE : okG wE -> length wE = Pe ->
  cE Pe (idx wE) = Z.of_N (cellsW wE) + 6 * Z.of_nat Pe + 8.
Proof.
  intros Hok Hl.
  pose proof (psiE_G Pe wE Hok Hl) as E1. rewrite psiE_cells in E1.
  pose proof (idx3 _ (okG_fex _ Hok)) as E2. rewrite Hl in E2. lia.
Qed.
Definition nEcE (p : nat) (G : N) : Z :=
  Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51.
Import lin3e22_aend.
(* Compare the two passes, one at the requested input t and one at
   the first pass's charge V + 2*PE + B + 12. Changing the input
   shifts the gap by the same amount. *)
Definition after_pass p V B g t :=
  let PE := (2*p+5)%nat in
  let life := V + 2*Z.of_nat PE + Z.of_N (cellsW (blkFast PE 0)) in
  Z.of_N g + t - (V + 2*Z.of_nat PE + B + 12) - 4 - life - Z.of_nat (lin3m3_ovf.cOvN PE).
(* The two contributions of the child price cancel. Only the
   argument Y and the fixed costs of this register remain. *)
Definition child_offset p Y e :=
  let P := (2*p+4)%nat in let PE := (2*p+5)%nat in
  let costs := cO (4*p+11) 0 + Z.of_nat (debc P) + lin3e16_chk.U16c P 4
    + Z.of_N (cellsW (blkFast PE 0)) + Z.of_nat (lin3m3_ovf.cOvN PE) in
  3 * (e + 2*Y + 4*Z.of_nat PE + 2 + costs) = 2*FF P + 60*Z.of_nat p + 238.
(* The same child consumes the register after either table column.
   Its increment is fixed once V, B and the outgoing gap are fixed. *)
Theorem registerE_child p g V B t e (gs : nat) lb K0 R X :
  let P := (2*p+4)%nat in
  let Y := V - (Z.of_N g - 4) + 2 in
  let Price := UcR P (Y - 8 * Z.of_nat p - 30) 4 in
  atRegisterE (2*p+5)%nat g V B (ls lb K0) (lin3m2_ahalf.WOv (2*p+5) *> [S0]^^gs *> R) X ->
  debB P = true -> 0 <= Y -> (7 <= g)%N ->
  child_at P (Z.to_N Y) -> child_offset p Y e -> Z.of_nat gs = after_pass p V B g t ->
  (debc P <= gs)%nat -> Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    Z.of_nat gf - UO (4*p+11) lin3t_round.t1 (N.to_nat sf) + (Z.of_nat nf + 3 * Z.of_N sf + 6) = t + e /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) =
      Price + 5 * (3 * B + 3 * (Z.of_N g - 4) + 2 * FF P + 60 * Z.of_nat p + 238) /\
    X -[tm]->+ cfgR (ls lb K0) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> R).
Proof.
  intros P Y Price (w & n & Hw & L & EV & C & Run) Hdeb HY Hg Cert Cost Pass Hcg Hroom.
  replace (2*p+5)%nat with (S P) in L,Run by (unfold P;lia).
  pose proof (cE_cellsW _ _ Hw L) as Ec.
  destruct (okG_blk _ Hw) as (_ & Hr & _). rewrite L in Hr.
  pose proof (psiE_G _ _ Hw L) as Ep. rewrite EV in Ep.
  set (rho := idx w) in *.
  assert (E : Z.of_N (Z.to_N Y) = psi (FE (S P) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S P) + 8) + 2).
  { rewrite Z2N.id by exact HY. unfold Y. lia. }
  destruct (Cert rho (g - 4)%N Hdeb ltac:(lia) ltac:(lia) E)
    as (ct & sf & inc & Ech & HsL).
  destruct (child_UV P rho (g - 4) ct _ sf 4 inc _ n Ech HsL) as (_ & EU & EN).
  replace (2*P+3)%nat with (4*p+11)%nat in * by (unfold P; clear; lia).
  assert (Hs : (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat) by (rewrite LpN_eq in HsL; lia).
  set (c := debc P) in *. set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout P - Kd P - 4)).
  exists sf,(N.to_nat inc+n)%nat,gf. split; [exact Hs|].
  change (Z.of_nat 4) with 4 in EU,EN.
  replace (psi (FE (S P) tE) rho - Z.of_N (g - 4)) with (Y - 8*Z.of_nat p - 30) in EU
    by (clear - Ep Hg Y P; unfold P,Y in *;lia).
  fold Price in EU.
  assert (Pay : 15 * (Z.of_nat (N.to_nat inc+n) + 3 * Z.of_N sf) =
    Price + 5 * (3 * B + 3 * (Z.of_N g - 4) + 2 * FF P + 60 * Z.of_nat p + 238)).
  { rewrite (Vreg_cO _ _ _ Hs), Ec in EN. rewrite <- EU. clear - EN C Hg P. unfold P in *. lia. }
  split; [|split; [exact Pay|]].
  - assert (Gap : Z.of_nat gf = Z.of_nat gs - Z.of_nat c - Uout P - Kd P - 4) by (unfold gf;clear - Hroom;lia).
    unfold child_offset in Cost. cbv zeta in Cost. rewrite lin3e16_chk.U16c_eq in Cost.
    change (Z.of_nat 4) with 4 in Cost. fold P c in Cost. unfold after_pass in Pass. cbv zeta in Pass.
    clearbody Price gf. unfold Y in Cost. clear - Pay Gap Pass Cost EU. lia.
  - eapply progress_trans; [exact Run|]. rewrite WOv_D7.
    replace gs with (c + (gs - c))%nat at 1 by (clear - Hcg;lia).
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run P rho (g - 4) ct (4*p+11) sf 4 inc c lb K0 n (gs-c) gf R Ech);
      unfold gf; clear - Hcg Hg Hroom; lia.
Qed.
Definition N15 p c K gA0 gB0 k : Z :=
  UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * nEcE p (GsL p c gA0 gB0 k) + 3 * (Z.of_N (Fb2L p c K gA0 gB0 k) - 4) + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103).
Theorem pre_child p c K gA0 gB0 NA NB k (KAc KBc : list nat) k0 jw1 (t : N) e (G : nat) X :
  (1 <= p)%nat -> 0 <= gA0 -> 0 <= gB0 -> cstOK p c = true -> kOK p K = true ->
  affineTo p c gA0 gB0 (S k) -> (1 <= k)%nat ->
  Forall (le 2%nat) KAc -> Forall (le 2%nat) KBc ->
  MemoAf p KAc KBc (Z.to_nat gA0) (Z.to_nat NA) -> MemoBf p KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NB) ->
  prefB p c K gA0 gB0 NA NB k k0 jw1 t = true -> Fin X ->
  lin3e29_chain.stopB p k0 jw1 K (GsL p c gA0 gB0 k) (Fb2L p c K gA0 gB0 k) = true -> debB (2 * p + 4) = true ->
  0 <= YgL p c K gA0 gB0 k -> (7 <= Fb2L p c K gA0 gB0 k)%N ->
  child_at (2 * p + 4) (Z.to_N (YgL p c K gA0 gB0 k)) -> child_offset p (YgL p c K gA0 gB0 k) e ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    Z.of_nat gf - UO (4*p+11) lin3t_round.t1 (N.to_nat sf) + (Z.of_nat nf + 3 * Z.of_N sf + 6) = Z.of_N t + e /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15 p c K gA0 gB0 k /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X))
    -[tm]->+
    cfgR (ls 0inf (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA)) nf
      (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros Hp HgA HgB HC HK Haff Hk1 HKA HKB MA MB HP HX HS Hdeb HY0 HF7 HCt Cost Hroom Hcg.
  pose proof (memo_step p c K gA0 gB0 NA NB k Hp HgA HgB HC HK Haff Hk1 KAc KBc HKA HKB MA MB k0 jw1 t G X HP HX) as R1.
  cbv zeta in R1. fold (GsL p c gA0 gB0 k) in R1. fold (Fb2L p c K gA0 gB0 k) in R1.
  set (Gs := GsL p c gA0 gB0 k) in *. set (Fb2 := Fb2L p c K gA0 gB0 k) in *.
  set (g1z := gSZ p K Gs (FbE p c gA0 gB0 k (Z.of_N t - 2))) in *.
  unfold StopCfg in R1.
  assert (Pass : Z.of_nat (Z.to_nat g1z) =
    after_pass p (EvES p (TsZ p K Gs + 2)) (stopCount p Gs) Fb2 (Z.of_N t)).
  { rewrite Z2Nat.id by lia. unfold g1z, gSZ, Fb2, Fb2L. fold Gs.
    unfold prefB in HP. cbv zeta in HP. fold (GsL p c gA0 gB0 k) in HP. fold Gs in HP. repeat (apply andb_prop in HP as [HP ?]).
    unfold endB in *. repeat match goal with B : (_ && _)%bool = true |- _ => apply andb_prop in B as [? ?] end.
    repeat match goal with B : Z.leb _ _ = true |- _ => apply Z.leb_le in B end.
    unfold after_pass, FbE. rewrite !Z2N.id by lia.
    destruct (kOK_more p K Hp HK) as [Ec Eq].
    unfold eEnd,aSZ,lifeSZ,stopCount. cbv zeta.
    rewrite Ec, (absQ_G p _ Hp), Eq. pose proof (lin3e9_unit.LpN_ge5 p Hp) as L. clear - L;lia. }
  destruct (registerE_child p Fb2 _ _ (Z.of_N t) e (Z.to_nat g1z) 0inf
     (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA) (mk6 *> [S0]^^G *> X) _
     (stopB_ok _ _ _ _ _ _ HS HK _ _) Hdeb HY0 HF7 HCt Cost Pass ltac:(lia) ltac:(lia))
    as (sf & nf & gf & HsL & Gap & EN & R2).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact Gap|]. split.
  change (EvES p (TsZ p K Gs + 2) - (Z.of_N Fb2 - 4) + 2) with (YgZ p K Gs Fb2 2) in EN.
  - unfold N15. fold Gs Fb2. unfold YgL. fold Gs Fb2. rewrite EN.
    unfold stopCount, nEcE. ring.
  - eapply evstep_progress_trans; [exact R1|]. exact R2.
Qed.
Lemma retS_two (x : nat) (Sk : list nat) v : retS (2%nat :: x :: Sk) v = retS Sk ([S0]^^(x - 2) *> mk6 *> v).
Proof. reflexivity. Qed.
End lin3e67_pre.

Module lin3e65_use.
Import lin3k_phi lin3d16_seeds lin3d25_comp lin3m1_shed lin3d26_hand lin3d27_levels lin3e65_tail.
Section Use.
Definition tokB1Z (m : nat) : Z := (2 ^ muZ (pk (S m)) - 240 * Z.of_nat (Lp m) - 150)%Z.
Lemma tokB1_val m : Z.of_nat (tokB1 m) = tokB1Z m.
Proof.
  unfold tokB1, tokB1Z, mS.
  pose proof (wk_room (S m) ltac:(lia)) as Hw. replace (S m - 1)%nat with m in Hw by lia.
  pose proof (six_Lp (pk (S m))) as H6.
  unfold wk in *. lia.
Qed.
End Use.
End lin3e65_use.

Module lin3e67_next.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_eA
 lin3d24_leftend lin3d25_comp lin3d26_debris lin3d26_hand lin3d27_death lin3d36_late lin3d38_level0 lin3d44_partial lin3e19_cert lin3e22_chk
 lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e29_m3 lin3e31_cert lin3e57_ev lin3e57_fun lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp
 lin3e67_pre.
Local Open Scope Z_scope.
Definition gAn' (m : nat) : nat := Z.to_nat (Uout (pk (S m)) + zAk m).
Definition gBn' (m : nat) : nat := Z.to_nat (gapB m).
Definition HBn (m : nat) : nat := S (mA (pk (S m) - 1) (gAn' m) (gBn' m) 0).
Definition PreI (K1 : list nat) (Q : nat) (tA : N) (t : N) (e : Z) : Prop := forall (G : nat) X, Fin X ->
  exists sf nf gf, (sf <= 2 * Lp Q)%nat /\ Z.of_nat gf = UO Q lin3t_round.t1 sf + e /\
    Z.of_nat nf + 3 * Z.of_nat sf = Z.of_N tA - 6 /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1 ++ KA)) nf (enc (phiO Q sf)) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Section NextG.
Variables (m : nat) (K1n : list nat) (tp tA : N).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Local Notation gAnG := (gAn' m).
Local Notation gBnG := (gBn' m).
Local Notation HBnG := (HBn m).
Hypothesis HK1 : Forall (le 2%nat) K1n.
Hypothesis Htp : (3 <= tp)%N.
Hypothesis HtA : (3 <= tA)%N.
Hypothesis PB : PreI K1n Q tA tp (eBk (S m)).
Hypothesis PA : PreI K1n Q tA tA (eAk (S m)).
Hypothesis LBA : Z.of_N tp - Z.of_N tA = eBk (S m) - eAk (S m).
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HzB2 : gapB m <= 2 ^ muZ (pk (S m)).
Definition KAg : list nat := [2%nat; N.to_nat tp] ++ K1n.
Definition KBg : list nat := [2%nat; tokB1 m; 2%nat; N.to_nat tA] ++ K1n.
Lemma SpQg : S p' = Q. Proof. pose proof (pk_ge (S m)). lia. Qed.
Lemma HBn_valg : Z.of_nat HBnG = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  unfold HBn, mA. rewrite SpQg.
  assert (E : eA p' gAnG gBnG 0 = zAk m).
  { unfold eA. cbn [eAB fst]. unfold eA0. rewrite SpQg. unfold gAn'. lia. }
  rewrite E. pose proof (gSB_locked m) as G. unfold aL in G.
  assert (0 <= 2 ^ muZ Q) by (apply Z.pow_nonneg; lia).
  rewrite mmem_S; [lia|]. rewrite <- G. lia.
Qed.
Lemma hA_valg : Z.of_nat (tokB1 m - 2) = Hblank Q (eAk (S m)) 1 gAnG.
Proof.
  pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  destruct (level_closed m) as (_ & _ & _ & HAe & _). cbv zeta in HAe.
  pose proof (cA_closed m) as HcA. unfold cA in HcA.
  unfold Hblank, gAn'. change (gterm 1) with 24. rewrite HAe. unfold zAk, aL in *. lia.
Qed.
Lemma runB_g (r : side) : Fin r ->
  Barr0 (retS KAg ([S0]^^HBnG *> r)) -[tm]->+
  cfgR (ls 0inf (KBg ++ KA)) 2 (enc (phiO p' (fresh p'))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gBnG *> r).
Proof.
  intro Hr.
  destruct (PB HBnG r Hr) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (level_closed m) as (_ & _ & _ & _ & HBe & _). cbv zeta in HBe.
  pose proof HBn_valg as EH.
  pose proof (tailB_run m (N.of_nat sf) (N.of_nat nf) (N.of_nat gf) (N.of_nat HBnG) (ls 0inf (K1n ++ KA)) r
                (LateComp_all (S m) ltac:(lia)) ltac:(rewrite Nat2N.id; exact HsL)
                ltac:(rewrite Nat2N.id; lia) ltac:(lia)) as R2.
  rewrite !Nat2N.id in R2.
  assert (ET : tokB3 (N.of_nat sf) (N.of_nat nf) = N.to_nat tA) by (unfold tokB3; lia).
  rewrite ET in R2.
  change (ls 0inf (KBg ++ KA)) with (ls 0inf ((2%nat :: tokB1 m :: (2%nat :: N.to_nat tA :: K1n)) ++ KA)).
  rewrite (ls_two 0inf 2 (tokB1 m) (2%nat :: N.to_nat tA :: K1n) KA).
  rewrite (ls_two 0inf 2 (N.to_nat tA) K1n KA).
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma runA_g (r : side) : Fin r ->
  Barr0 (retS KBg r) -[tm]->+
  cfgR (ls 0inf (KAg ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gAnG *> mk6 *> r).
Proof.
  intro Hr.
  assert (HX : Fin (mk6 *> r)) by (apply Fin_app; exact Hr).
  change (retS KBg r) with (retS (2%nat :: tokB1 m :: ([2%nat; N.to_nat tA] ++ K1n)) r).
  rewrite retS_two.
  destruct (PA (tokB1 m - 2)%nat (mk6 *> r) HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (child_comp1 m sf nf gf (tokB1 m - 2) gAnG (ls 0inf (K1n ++ KA)) (mk6 *> r)
              HsL Eg hA_valg) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LBA Htp. lia. }
  rewrite Etok in R2.
  change (ls 0inf (KAg ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Theorem memo_nextG :
  Forall (le 2%nat) KAg /\ Forall (le 2%nat) KBg /\
  (forall NAx, MemoAf p' KAg KBg gAnG NAx) /\ (forall NBx, MemoBf p' KAg KBg gAnG gBnG NBx) /\
  (forall NB0, (HBnG <= NB0)%nat -> MemoB0f p' KAg KBg gAnG gBnG NB0) /\
  Z.of_nat HBnG = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - unfold KAg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - unfold KBg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [unfold tokB1; lia|].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - intros NAx n v Hv _. apply progress_evstep. rewrite SpQg.
    exact (runA_g ([S0]^^n *> v) (Fin_pow n v Hv)).
  - intros NBx n v Hv _. apply progress_evstep. fold HBnG.
    exact (runB_g (mk6 *> [S0]^^n *> v) (Fin_app mk6 _ (Fin_pow n v Hv))).
  - intros NB0 HN n v Hv Hn. apply progress_evstep. fold HBnG.
    pose proof (runB_g ([S0]^^(n - HBnG) *> v) (Fin_pow _ v Hv)) as R.
    assert (E : forall a b, [S0]^^a *> [S0]^^b *> v = [S0]^^(a + b) *> v)
      by (intros a b; rewrite lpow_add, Str_app_assoc; reflexivity).
    rewrite !E in R.
    assert (HgH : (gBnG <= HBnG)%nat).
    { pose proof HBn_valg as EH. unfold gBn'. pose proof HzB2. lia. }
    replace (HBnG + (n - HBnG))%nat with n in R by lia.
    replace (gBnG + (n - HBnG))%nat with (n - (HBnG - gBnG))%nat in R by lia.
    exact R.
  - exact HBn_valg.
Qed.
End NextG.
End lin3e67_next.
