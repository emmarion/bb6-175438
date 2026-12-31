(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late
 d27_to_s14_ffast e19_to_e29_pass e22_aend_to_aend e22_to_e57_ev e9_to_e16_pi one_marker r2_to_r6_sym r_to_t_count.
From L3 Require lin3e16_child lin3d38_level0 lin3e55_off.
From L3 Require lin3e16_lives.
From L3 Require Import lin3zh_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e29_first.
Local Open Scope N_scope.
(* The value of a fresh register of p+1 letters behind p+1 markers. *)
Lemma EvEF_sq p G : (15 * lin3e55_off.EvEF (S p) (S p) G
  = 65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * lin3e22_fam.freshPrice (S p) G - 76)%Z.
Proof.
  unfold lin3e55_off.EvEF. rewrite lin3e22_aend.exitV_15, !lin3e22_aend.p16.
  replace (Z.of_nat (S (S p + S p))) with (Z.of_nat p + Z.of_nat p + 3)%Z by lia. rewrite !Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
End lin3e29_first.

Module lin3e56_memo.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3b2_sim lin3d1_sim6 lin3d24_leftend lin3d38_level0 lin3s3_ret lin3e23_body
 lin3e23_seq lin3e25_body.
Lemma ge2_ok Tk : forallb (N.leb 2) Tk = true -> Forall (le 2) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; cbn [forallb map]; intro H; [constructor|].
  apply andb_prop in H as [H1 H2]. apply N.leb_le in H1. constructor; [lia|exact (IH H2)].
Qed.
Definition lmL (Tk : list N) : list run := (S0, 2%N) :: (S1, 2%N) :: stackN Tk ++ KAR.
Definition DgF (P : nat) : list nat := lin3e1b_fastphi2.phiONW2 P (2 * lin3b1_jump.LpN P - 2).
Definition memW (P : nat) : list run := regR (enc (DgF P)) t1.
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
  rewrite lm_out_denF, stackN_den, KAR_den, lin3w_wipe.ls_append.
  destruct (lin3s2_train.memOK_eq _ _ H) as [_ ->]. reflexivity.
Qed.
Lemma member_end P Tk T : lin3s2_train.memOK P (DgF P) = true ->
  denote (C, lmL Tk, S1, memW P ++ T) =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den T 0inf).
Proof. exact (member_frame P Tk T 0inf). Qed.

Lemma run_seed p n start finish gap rest suffix :
  lin3s2_train.memOK p (DgF p) = true ->
  steps OpenEnd n (seedInput start gap) = (C, lmL finish, S1, memW p ++ suffix ++ [(S0,rest)]) ->
  forall G X, (gap <= G)%N ->
  Barr0 (retS (map N.to_nat start) ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (map N.to_nat finish ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> den (suffix ++ (S0, (rest + (G - gap))%N) :: X) 0inf).
Proof.
  intros HM HW G X HG.
  pose proof (run_open _ _ _ HW ([S0]^^(N.to_nat (G - gap)) *> den X 0inf)) as R.
  rewrite seed_input, (member_frame _ _ _ _ HM), den_app in R. cbn [den] in R.
  rewrite <- !lin3b1_jump.zeros_add in R.
  replace (N.to_nat gap + N.to_nat (G - gap)) with (N.to_nat G) in R by lia.
  rewrite den_app. cbn [den]. rewrite N2Nat.inj_add. exact R.
Qed.
Section Chk.
Variables (p : nat) (gA0 gB0 NA : Z) (TkA TkB : list N) (gSB gSA : N) (stepsB stepsA : positive).
Local Notation KAc := (map N.to_nat TkA).
Local Notation KBc := (map N.to_nat TkB).
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition MemoSt : Prop :=
  Forall (le 2) KAc /\ Forall (le 2) KBc /\
  MemoAf p KAc KBc gAn (Z.to_nat NA) /\
  MemoBf p KAc KBc gAn gBn.
Theorem seed_runs :
  forallb (N.leb 2) TkA = true -> forallb (N.leb 2) TkB = true ->
  1 <= p -> (0 <= gA0)%Z -> (0 <= gB0)%Z ->
  (1 <= Z.of_N gSB)%Z -> (WA p - cAC (S p) - 3 * zA p gA0 gB0 0 = Z.of_N gSB)%Z ->
  (Z.of_N gSA <= NA)%Z ->
  lin3s2_train.memOK p (DgF p) = true -> lin3s2_train.memOK (S p) (DgF (S p)) = true ->
  steps OpenEnd stepsB (seedInput TkA gSB) =
    (C, lmL TkB, S1, memW p ++ [(S0, Z.to_N gB0)]) ->
  steps OpenEnd stepsA (seedInput TkB gSA) =
    (C, lmL TkA, S1, memW (S p) ++ [(S0, Z.to_N gA0); (S1, 6%N); (S0, gSA)]) ->
  MemoSt.
Proof.
  intros HTA HTB Hp HA HB Positive Size Room MB MA B A.
  pose proof (run_seed p stepsB TkA TkB gSB (Z.to_N gB0) [] MB B) as RB.
  pose proof (run_seed (S p) stepsA TkB TkA gSA gSA [(S0, Z.to_N gA0); (S1, 6%N)] MA A) as RA.
  assert (EB : N.to_nat gSB = S (mA p gAn gBn 0)).
  { pose proof (mA0_eq p gA0 gB0 Hp HA HB ltac:(lia)). lia. }
  split; [apply ge2_ok; assumption|]. split; [apply ge2_ok; assumption|].
  split; intros n v [X ->] Hn.
  - pose proof (RA (N.of_nat n) X ltac:(lia)) as R. cbn [app den] in R.
    replace (gSA + (N.of_nat n - gSA))%N with (N.of_nat n) in R by lia. rewrite Nat2N.id, Z_N_nat in R. exact R.
  - pose proof (RB (N.of_nat n) X ltac:(lia)) as R. cbn [app den] in R. rewrite Nat2N.id in R.
    replace (N.to_nat (Z.to_N gB0 + (N.of_nat n - gSB))) with (gBn + (n - S (mA p gAn gBn 0))) in R by lia. exact R.
Qed.
End Chk.
Record Lv := mkLv { lp : nat; lgA : Z; lgB : Z; lNA : Z; lTkA : list N; lTkB : list N }.
Definition lvSt (l : Lv) : Prop := MemoSt (lp l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l).
End lin3e56_memo.

Module lin3e29_m3.
Import lin3d25_train lin3e23_body lin3e23_seq lin3e25_body.
Local Open Scope Z_scope.
Section Step.
Variables (p : nat) (gA0 gB0 NA : Z) (k : nat).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis Haff : affineTo p gA0 gB0 (S k).
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation zb := (zB p gA0 gB0 k).
Notation Gs := (GsF p (S k) gA0 gB0).
Definition eEnd (h : Z) : Z := 4 * zb + (h - WB p) + cAC p.
Definition FbE (h : Z) : N := Z.to_N (eEnd h - KdC p).
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn.
Theorem turn_odd h : 0 <= h -> KdC p <= eEnd h -> NA <= WB p - cAC p - 3 * zB p gA0 gB0 0 ->
  Turn (S p) (dts (S p)) (visK p KAc gAn gBn (S k)) Gs (Z.to_nat h) (FbE h).
Proof using Hp HgA HgB Haff HKB MA MB.
  intros H0 He HNA.
  destruct (consts (S p) ltac:(lia)) as (EUA & _). destruct (consts p ltac:(lia)) as (_ & ECB & EKd).
  destruct (affine_runs p gA0 gB0 Hp HgA HgB (S k) ltac:(lia) Haff) as (Ar & Br & EHA0).
  pose proof (z_eq p gA0 gB0 Hp HgA HgB (S k) Haff) as HZ. destruct (HZ k ltac:(lia)) as [_ EBk]. destruct (HZ (S k) (le_n _)) as [EAk _].
  assert (ES : eT p gAn gBn (S k) (Z.to_nat h) = eEnd h).
  { rewrite eT_S, stepm_eq, EBk, ECB, Z2Nat.id by exact H0. reflexivity. }
  pose proof (visit_turn p Hp KAc KBc gAn gBn (Z.to_nat NA) HKB MA MB (S k) (Z.to_nat h) Ar Br ltac:(discriminate)) as T.
  unfold visG in T. rewrite ES, EKd, EAk, EUA in T. apply T; [exact He|]. change (Z.to_nat NA <= HA p gAn gBn 0)%nat. lia.
Qed.
End Step.
End lin3e29_m3.

Module lin3e65_child.
Import lin3d18_frame lin3e16_child.
Local Open Scope Z_scope.
Definition UcR (P : nat) (Y : Z) : Z :=
  22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 127 - 30 * FF P * Y.
End lin3e65_child.

Module lin3e67_pre.
Import lin3e16_child lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3d38_level0
 lin3e16_child lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_word lin3e22_fam lin3e23_body lin3e25_body lin3e29_pass lin3e16_lives lin3e65_child
 lin3d25_train.
Local Open Scope Z_scope.
Lemma cE_cellsW Pe wE : okG wE -> length wE = Pe ->
  cE Pe (idx wE) = Z.of_N (cellsW wE) + 6 * Z.of_nat Pe + 8.
Proof.
  intros Hok Hl.
  pose proof (psiE_G Pe wE Hok Hl) as E1. rewrite psiE_cells in E1.
  pose proof (idx3 _ (okG_fex _ Hok)) as E2. rewrite Hl in E2. lia.
Qed.
(* The two contributions of the child price cancel. Only the
   argument Y and the fixed costs of this register remain. *)
Definition child_offset p Y e :=
  let P := (2*p+4)%nat in let PE := (2*p+5)%nat in
  let costs := cO (4*p+11) 0 + Z.of_nat (debc P) + U16 P
    + Z.of_N (lin3r20_round.gB PE 0) + Z.of_nat (lin3m2_ahalf.cOv PE) in
  3 * (e + 2*Y + 4*Z.of_nat PE + 2 + costs) = 2*FF P + 60*Z.of_nat p + 238.
(* The two prices of the child, times 15. A row of a - 2 blanks sends out the register that the child reads, and Y is what
   is left of the value of that register behind the gap. *)
Definition price15 p a Y : Z :=
  UcR (2 * p + 4) (Y - 8 * Z.of_nat p - 30) + 5 * (3 * (a - Y) + 2 * FF (2 * p + 4) + 48 * Z.of_nat p + 178).
Definition PreI (K1 : list nat) (Q : nat) (tA : N) (t : N) (e : Z) : Prop := forall (G : nat) X, Fin X ->
  exists sf nf gf, (sf <= 2 * Lp Q)%nat /\ Z.of_nat gf = UO Q lin3t_round.t1 sf + e /\
    Z.of_nat nf + 3 * Z.of_nat sf = Z.of_N tA - 6 /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1 ++ KA)) nf (enc (phiO Q sf)) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
(* A row of h - 2 blanks in front of the stack K turns to the stop, and a longer row leaves a longer gap there. The row of
   a - 2 blanks that the overflow of the stop leaves gives the gap that leaves Y of the value. *)
Definition turnsAt M q K G Y : Prop := let V := lin3e55_off.EvEF M q G in let a := lin3e55_off.aF M q G in
  forall h, 2 <= h -> 0 <= V - Y + 6 + (h - a) ->
  Turn M (dts q) K G (Z.to_nat (h - 2)) (Z.to_N (V - Y + 6 + (h - a))).
(* A table column on a stack K. The input x turns to a stop, and the overflow there leaves a row of a - 2 blanks. That row
   turns to the same stop, and the child reads the register that lands there. Its price does not depend on x; a longer
   input only makes the outgoing gap longer. *)
Theorem prefix_law p M q K G Y x e :
  let V := lin3e55_off.EvEF M q G in let a := lin3e55_off.aF M q G in let T := price15 p a Y / 15 + 6 in
  Forall (le 2%nat) K -> (M + q = 2 * p + 2)%nat -> crosses q M G -> turnsAt M q K G Y -> 2 <= a -> 0 <= Y -> Y + 48 * Z.of_nat p + 120 <= V ->
  child_at (2 * p + 4) (Z.to_N Y) -> child_offset p Y e -> 3 * (a - e) + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 238 <= 3 * x ->
  PreI K (4 * p + 11) (Z.to_N T) (Z.to_N x) (x - T + e).
Proof.
  intros V a T HK EM CX HT A2' HY YV Cert Cost Low H R HR.
  set (P := (2 * p + 4)%nat) in *. set (PE := (2 * p + 5)%nat). set (B := lin3e55_off.cntE M q G).
  assert (EPE : (M + q + 3 = PE)%nat) by (unfold PE; clear - EM; lia).
  assert (Ea : a = V + 2 * Z.of_nat PE + B + 12) by (rewrite <- EPE; unfold a, lin3e55_off.aF, V, B; clear; lia).
  pose proof (U16_nonneg P) as U0. assert (C0 : 24 * Z.of_nat p + 75 <= cO (4 * p + 11) 0) by (change 0%N with (N.of_nat 0); rewrite one_marker.cO_dsum; clear; lia).
  assert (Room : a + Y - 2 + 2 * Z.of_nat PE + Z.of_nat (debc P) + U16 P + 16 * Z.of_nat p + 48 + Z.of_N (lin3r20_round.gB PE 0) + Z.of_nat (lin3m2_ahalf.cOv PE) <= x).
  { unfold child_offset in Cost. cbv zeta in Cost. fold P PE in Cost. clear - Cost Low HY C0. lia. }
  set (f2 := Z.to_N (V - Y + 6)). set (f1 := Z.to_N (V - Y + 6 + (x - a))).
  assert (Ef2 : Z.of_N f2 = V - Y + 6) by (unfold f2; clear - YV; lia).
  assert (Ef1 : Z.of_N f1 = V - Y + 6 + (x - a)) by (unfold f1; clear - YV Room HY U0; lia).
  pose proof (HT x ltac:(clear - Room HY U0 A2'; lia) ltac:(fold V a; clear - Ef1; lia)) as T1.
  pose proof (HT a A2' ltac:(fold V a; clear - YV; lia)) as T2. fold V a in T1, T2. fold f1 in T1.
  replace (V - Y + 6 + (a - a)) with (V - Y + 6) in T2 by (clear; lia). fold f2 in T2.
  pose proof (lin3e55_off.arrives M q G f1 CX) as A1.
  pose proof (lin3e55_off.arrives M q G f2 CX) as A2.
  unfold lin3e55_off.arrivesF in A1, A2. rewrite EPE in A1, A2. fold V B in A1, A2.
  pose proof (fresh_ovf _ _ _ _ _ _ _ A1 ltac:(clear - Ef1 Room U0; lia)) as O1.
  replace (Z.to_nat (x - 2)) with (N.to_nat (Z.to_N x) - 2)%nat in T1 by (clear; lia). rewrite Ea in T2.
  pose proof (memo_prefix M _ K G HK PE _ _ _ _ _ H R T1 O1 T2 HR) as R1.
  set (gs := Z.to_nat (Z.of_N f1 - 4 - _ - _)) in *.
  assert (Pass : Z.of_nat gs = Z.of_N f2 - a + x - 4 - (V + 2 * Z.of_nat PE + Z.of_N (lin3r20_round.gB PE 0)) - Z.of_nat (lin3m2_ahalf.cOv PE))
    by (unfold gs; clear - Room U0 Ef1 Ef2; lia).
  assert (Hroom : Z.of_nat (debc P) + U16 P + 16 * Z.of_nat p + 48 <= Z.of_nat gs) by (clear - Room Pass Ef2; lia). clearbody gs. clear Room T1 T2 O1 A1 HT.
  destruct (A2 (ls 0inf (K ++ KA)) (lin3m2_ahalf.WOv PE *> [S0]^^gs *> mk6 *> [S0]^^H *> R)) as (w & n & c & Hw & L & Fee & EV & C & Run).
  assert (Cf : (c <= f2)%N) by (clear - Fee Ef2 YV; unfold PE in Fee; lia). specialize (Run Cf).
  replace PE with (S P) in R1,L,Run by (unfold P,PE;lia).
  pose proof (cE_cellsW _ _ Hw L) as Ec.
  destruct (okG_blk _ Hw) as (_ & Hr & _). rewrite L in Hr.
  pose proof (psiE_G _ _ Hw L) as Ep.
  set (rho := idx w) in *.
  assert (E : Z.of_N (Z.to_N Y) = psi (FE (S P) tE) rho - Z.of_N (f2 - c) + (4 * Z.of_nat (S P) + 8) + 2).
  { rewrite Z2N.id by exact HY. clear - Ep EV Ef2 Cf YV. lia. }
  destruct (Cert rho (f2 - c)%N ltac:(lia) E) as (sf & inc & d & HsL & Dle & Child & EU & EN).
  replace (2*P+3)%nat with (4*p+11)%nat in * by (unfold P; clear; lia). assert (Dl : Z.of_N d <= 16 * Z.of_nat p + 48) by (clear - Dle; lia).
  assert (Hs : (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat) by (rewrite LpN_eq in HsL; clear - HsL; lia).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat (debc P) - U16 P + 4 - Z.of_N d)).
  replace (psi (FE (S P) tE) rho - Z.of_N (f2 - c)) with (Y - 8*Z.of_nat p - 30) in EU
    by (clear - Ep EV Ef2 Cf YV P; unfold P in *;lia).
  replace (15 * (psi (FO (4*p+11) tE) sf + Z.of_N d)) with (15 * (psi (FO (4*p+11) tE) sf + Z.of_N d - 4) + 60) in EU by ring.
  assert (EU' : 15 * (psi (FO (4*p+11) tE) sf + Z.of_N d - 4) = UcR P (Y - 8*Z.of_nat p - 30)) by (unfold UcR; clear - EU; lia). clear EU. rename EU' into EU. rewrite psiO_cells in EU.
  assert (Pay : (Z.of_nat (N.to_nat inc+n) + 3 * Z.of_N sf) * 15 = price15 p a Y).
  { unfold price15. fold P. rewrite Ec in EN. rewrite <- EU, Ea. clear - EN C Ef2 Cf YV P. unfold P, PE in *. lia. }
  assert (ET : T = Z.of_nat (N.to_nat inc+n) + 3 * Z.of_N sf + 6) by (unfold T; rewrite <- Pay, Z.div_mul by discriminate; reflexivity).
  exists (N.to_nat sf),(N.to_nat inc+n)%nat,gf. split; [exact Hs|]. split; [|split; [rewrite ET; clear; lia|]].
  - assert (Gap : Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - U16 P + 4 - Z.of_N d) by (unfold gf;clear - Hroom Dl;lia).
    unfold child_offset in Cost. cbv zeta in Cost. fold P PE in Cost.
    unfold price15 in Pay. fold P in Pay.
    rewrite (one_marker.UO_psi _ _ Hs), N2Nat.id, psiO_cells, ET.
    clearbody gf T. unfold P, PE in *. clear - Pay Gap Pass Cost EU Ef2. lia.
  - eapply evstep_progress_trans; [exact R1|]. eapply evstep_progress_trans; [exact Run|]. rewrite lin3d31_orbit.phiO_N.
    apply (Child _ n gs gf _). unfold gf. clear - Hroom Dl. lia.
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
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d20_eA lin3d24_leftend
 lin3d25_comp lin3d26_hand lin3d38_level0 lin3d44_partial lin3e23_body lin3e23_seq lin3e25_body lin3e57_fun lin3e65_tail lin3e65_use lin3e65_const
 lin3e67_pre.
Local Open Scope Z_scope.
Definition gAn' (m : nat) : nat := Z.to_nat (Uout (pk (S m)) + zAk m).
Definition gBn' (m : nat) : nat := Z.to_nat (gapB m).
Definition HBn (m : nat) : nat := S (mA (pk (S m) - 1) (gAn' m) (gBn' m) 0).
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
                ltac:(rewrite Nat2N.id; exact HsL)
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
(* The register that reads the shorter row meets the marker at an odd offset and lands. It records the token tp and starts
   fresh, whatever is behind the gap. *)
Lemma run_short (H h : nat) X : Fin X -> (32 * Q + 30 <= H)%nat -> Z.of_nat H = Hblank Q (eAk (S m)) 1 h ->
  Barr0 (retS ([2%nat; N.to_nat tA] ++ K1n) ([S0]^^H *> X)) -[tm]->+
  cfgR (ls 0inf (KAg ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^h *> X).
Proof.
  clear PB HzA. intros HX HH EH.
  destruct (PA H X HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (level_closed m) as (_ & _ & T & EA & _). cbv zeta in T, EA. pose proof (pk_ge (S m)) as HQ.
  assert (exists b, Lp m = 4 * b + 1)%nat as [b Eb] by (destruct m as [|q]; [exists 0%nat|exists (Lp q)]; reflexivity).
  assert (Od : Z.odd (eAk (S m)) = true) by (apply Z.odd_spec; exists (- 27 - 89 * Z.of_nat (Lp m)); lia).
  assert (F : one_marker.fits Q (eAk (S m)) H).
  { split; [lia|]. split; [lia|]. intros _. split; [lia|]. split; [|lia].
    assert (C : lin3d32_rho.c1 Q = Tthr Q + 2) by (rewrite lin3d32_climb.c1_formula by lia; unfold Tthr, lin3d14_kappa.e; lia).
    rewrite C, T, EA, Eb. unfold landing.room, pk. rewrite Eb. lia. }
  destruct (one_marker.one_marker Q sf nf (eAk (S m)) (ls 0inf (K1n ++ KA)) gf H h X) as (mm & Hm & R2); [lia|exact HsL|exact F|exact Eg|rewrite Od; exact EH|].
  rewrite Od in Hm. change (gterm 1) with 24 in Hm. change (gterm 0) with 0 in Hm.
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
Lemma runA_g (r : side) : Fin r ->
  Barr0 (retS KBg r) -[tm]->+
  cfgR (ls 0inf (KAg ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gAnG *> mk6 *> r).
Proof.
  intro Hr. change (retS KBg r) with (retS (2%nat :: tokB1 m :: ([2%nat; N.to_nat tA] ++ K1n)) r).
  rewrite retS_two. apply run_short; [apply Fin_app; exact Hr| |exact hA_valg].
  pose proof (pk_ge (S m)). pose proof (one_marker.Lp_wide Q ltac:(lia)). unfold tokB1, lin3m1_shed.mS, wk, pk in *. lia.
Qed.
Theorem memo_nextG :
  Forall (le 2%nat) KAg /\ Forall (le 2%nat) KBg /\
  (forall NAx, MemoAf p' KAg KBg gAnG NAx) /\ MemoBf p' KAg KBg gAnG gBnG.
Proof.
  split; [|split; [|split]].
  - unfold KAg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - unfold KBg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [unfold tokB1; lia|].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - intros NAx n v Hv _. apply progress_evstep. rewrite SpQg.
    exact (runA_g ([S0]^^n *> v) (Fin_pow n v Hv)).
  - intros n v Hv Hn. apply progress_evstep. fold HBnG in Hn |- *.
    pose proof (runB_g ([S0]^^(n - HBnG) *> v) (Fin_pow _ v Hv)) as R. rewrite <- !lin3b1_jump.zeros_add in R.
    replace (HBnG + (n - HBnG))%nat with n in R by lia. exact R.
Qed.
End NextG.
End lin3e67_next.
