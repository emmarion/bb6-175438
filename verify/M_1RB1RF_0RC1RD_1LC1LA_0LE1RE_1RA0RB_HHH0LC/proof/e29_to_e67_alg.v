(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d20_to_d39_inst
 d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval e16_to_e16_chk e17_to_e19_step e19_to_e21_chk e22_aend_to_aend e22_to_e55_even
 e29_to_e55_aoff m1_to_m2_reent.
From L3 Require lin3e31_cert lin3e65_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e29_chain.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_train lin3d28_dd lin3d31_child lin3s7_blk lin3e17_abs
 lin3e17_val lin3e19_can lin3e19_cert lin3e13_turn lin3e21_chk lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e25_stop
 lin3e29_stop lin3e29_first.
Local Open Scope N_scope.
Definition TsZ (p : nat) (K : lev) (G : N) : Z := (EvF K + 4 ^ Z.of_nat (S (S p)) - Z.of_N G)%Z.
Definition stopB (p k0 jw1 jw : nat) (K : lev) (G g : N) : bool :=
  let T := TsZ p K G in
  let y := Z.to_N T - 2 * p4 (S p) in
  Nat.leb 2 k0 && Nat.leb k0 jw && Nat.leb (2 * k0 + jw) p && Nat.leb k0 jw1 && Nat.leb jw1 p && (4 * N.of_nat (S (S p) + p) + 7 <=? p4 k0) &&
  (0 <=? T)%Z && (2 * p4 (S p) <=? Z.to_N T) && (y mod 4 =? 0) && (y + 2 <? 2 * p4 (S p)) &&
  negb ((y / p4 jw1) mod 4 =? 3) && okb (lowW y jw1) &&
  negb (((4 * y + 8) / p4 jw) mod 4 =? 3) && okb (lowW (4 * y + 8) jw) && (1 <=? G) && (4100 <=? g).
Lemma p4_Z a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem stopB_ok p k0 jw1 jw K G g : stopB p k0 jw1 jw K G g = true -> kOK p K = true -> forall n l rr,
  StopOut p (TsZ p K G + 2) (wFresh (S p)) G n g l rr.
Proof.
  intros H HK n l rr. unfold stopB in H. cbv zeta in H.
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H; apply N.eqb_neq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  end.
  destruct (kOK_ok p K HK) as (EE & _ & _).
  destruct (fresh_reg (S p) ltac:((clear; lia))) as (_ & Hw & Lw & Hi1).
  set (T := TsZ p K G) in *. set (y := Z.to_N T - 2 * p4 (S p)) in *.
  assert (ET : Z.of_N (y + 2 * p4 (S p)) = T) by (unfold y; (clear - H3 H5 H6 H8 T y; lia)).
  rewrite <- ET.
  apply (e29_stop_r0 p k0 jw) with (jw1 := jw1); try assumption.
  rewrite ET. unfold T, TsZ. rewrite EE, p4_Z. reflexivity.
Qed.
Definition YsZ (p : nat) (K : lev) (G g : N) : Z := (EvES p (TsZ p K G + 2) - (Z.of_N g - 4))%Z.
Definition passB1 (p j : nat) (K : lev) (G g : N) : bool :=
  let Y := YsZ p K G g in
  (0 <=? Y)%Z && (Z.to_N Y mod 4 =? 0) && (Z.to_N Y <? p4 (S (2 * p + 5))) &&
  Nat.leb 1 j && Nat.leb j (2 * p + 5) && negb ((Z.to_N Y / p4 j) mod 4 =? 3) && okb (lowW (Z.to_N Y) j) &&
  (4 * N.of_nat (2 * p + 5) + 7 <=? p4 j) && (5 <=? g).
Definition wJs (p : nat) (K : lev) (G g : N) : list ps := lowW (Z.to_N (YsZ p K G g)) (2 * p + 5).
Definition cntZ (p : nat) (K : lev) (G g : N) : Z :=
  (2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N g + 10
   - Z.of_N (cellsW (wJs p K G g)))%Z.
Definition firstToks (p : nat) (K : lev) (G g : N) : list nat :=
  match stk (dg (wJs p K G g)) with
  | s :: K' => lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; Z.to_nat (cntZ p K G g)]
  | [] => []
  end.
Theorem stop_first p k0 jw1 jw jp K G g l R : (1 <= p)%nat ->
  stopB p k0 jw1 jw K G g = true -> kOK p K = true -> passB1 p jp K G g = true -> debB (2 * p + 3) = true ->
  cfgR l 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
       (Dd *> [S0]^^(N.to_nat g) *> WOv (2 * p + 4) *> [S0]^^(debc (2 * p + 3)) *> R))
  -[tm]->+
  cfgR (ls l (firstToks p K G g)) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) R.
Proof.
  intros Hp HS HK HPa Hdeb.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  pose proof (deb_dsweep (2 * p + 3) Hdeb) as Hd.
  replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia.
  rewrite (WOv_D7 (S (2 * p + 3))). rewrite (Vpl_head (2 * p + 3) ltac:(lia)) in Hd |- *.
  pose proof (stopB_ok p k0 jw1 jw K G g HS HK 2%nat l
                (D7 (T1 :: T0 :: V2pl (2 * p + 3)) (tc tE *> [S0]^^(debc (2 * p + 3)) *> R))) as HO.
  unfold passB1 in HPa. cbv zeta in HPa. repeat (apply andb_prop in HPa as [HPa ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H; apply N.eqb_neq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  end.
  assert (HokJ : okW (lowW (Z.to_N (YsZ p K G g)) (2 * p + 5))) by (apply (okW_low _ (2 * p + 5) jp); assumption).
  destruct (e29_stop_pass p (TsZ p K G + 2) (wFresh (S p)) G 2 g l (debc (2 * p + 3)) _ _ R Hp Hw Lw HO
              ltac:(assumption) ltac:(assumption) ltac:(assumption) HokJ ltac:(assumption) Hd)
    as (s & K' & cnt & Es & Ec & Rn).
  fold (YsZ p K G g) in Es, Ec. fold (wJs p K G g) in Es, Ec.
  unfold firstToks. rewrite Es.
  assert (Ecnt : Z.to_nat (cntZ p K G g) = cnt) by (unfold cntZ; change (Z.of_nat 2) with 2%Z in Ec; (clear - Ec H3 H7 Hp;lia)).
  rewrite Ecnt, ER, <- hc_dts. exact Rn.
Qed.
Section Chain.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z) (k0w jw j0 N1 : nat) (Fb0 : N).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : (0 <= gA0)%Z.
Hypothesis HgB : (0 <= gB0)%Z.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis HW : winsB p k0w jw kap j0 = true.
Hypothesis Hk : (1 <= kap)%nat.
Hypothesis HP : (kap + 2 <= S p)%nat.
Hypothesis Hj : (2 * N1 + kap + 2 <= S p)%nat.
Hypothesis HB : bodyB p c K kap gA0 gB0 NA NB 0 N1 Fb0 = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation RSx := (RS p gAn gBn (xqN kap) 0 Fb0).
Definition gapZ (d : nat) : Z := gK p K (xqN kap d) (FbQ p c K kap gA0 gB0 0 Fb0 d).
Lemma RS_gap R0 d : (d < N1)%nat ->
  RSx R0 (S d) = WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gapZ d)) *> RSx R0 d.
Proof using Hp HgA HgB HC HK HW Hk HP Hj HB.
  intro Hd. rewrite RS_S. destruct (kOK_ok p K HK) as (_ & _ & Eg). rewrite Eg.
  rewrite (FbS_FbQ p c K kap gA0 gB0 NA NB Hp HgA HgB HC HK k0w jw j0 0 N1 Fb0 HW Hk HP Hj HB d ltac:(lia)).
  reflexivity.
Qed.
End Chain.
End lin3e29_chain.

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
Lemma bhalfF k h X : Fin X ->
  (forall i, i < k -> mOK p (eB i) (HB i)) -> mOK p (eB k) h -> (Kd p <= stepm p (eB k) h)%Z ->
  NB <= hd O (map HB (seq 0 k) ++ [h]) -> NA <= HA 0 ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h]) X)) -[tm]->*
  SA (S k) (Z.to_N (stepm p (eB k) h - Kd p)) X.
Proof using Hp HKB MA MB.
  intros HX HBa HBs HKd HNB HNA.
  pose proof (walk_seq p Hp eB HB (eB_S p gA0 gB0) k h (ls 0inf (KBc ++ KA)) X HBa HBs) as W5.
  rewrite <- (gB0_eq p Hp gA0 gB0) in W5.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 (S k))) with (map mB (seq 0 (S k))) in W5.
  rewrite <- ls_app' in W5.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 k) ++ [h]) X)).
  { destruct (map HB (seq 0 k) ++ [h]) as [|h0 T] eqn:EL.
    - destruct (map HB (seq 0 k)); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h0 (trainR T X) (Fin_trainR T X HX) HNB). }
  destruct HBs as (_ & _ & _ & HBpos).
  set (eE := stepm p (eB k) h) in *.
  pose proof (lin3m1_shed.train_free_x p eE (Z.to_nat (Uout p + eE)) 0inf []
                (dstk (map mB (seq 0 (S k))) ++ KBc ++ KA) 2 X Hp (Forall_nil _) ltac:(lia) HKd) as W6.
  cbn [app] in W6.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W6. cbn [hd tl lin3w_episodes.fw fold_left] in W6.
  rewrite (rs_tl0_rep 6) in W6.
  change lin3d27_death.Ddeath with Dd in W6.
  rewrite death_tail in W6.
  change (6 * Lp p) with gd in W6.
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 k)) (gd - 1)
                ([S0] *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eE - Kd p)) *> X)) HKB) as W7.
  change (mB 0 :: map mB (seq 1 k)) with (map mB (seq 0 (S k))) in W7.
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep.
  eapply progress_trans; [exact W6|].
  eapply progress_evstep_trans; [exact W7|].
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  rewrite trainR_snoc0 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 k)) ++ [gd])
                 (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eE - Kd p)) *> X)))).
  { apply Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  unfold lin3e23_body.SA.
  replace (N.to_nat (Z.to_N (eE - Kd p))) with (Z.to_nat (eE - Kd p)) by lia.
  change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app trainR].
  rewrite (map_map mB S) in W8 |- *. change (fun i => S (mB i)) with HA in W8 |- *.
  exact W8.
Qed.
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
  exact (bhalfF k h X HX HBa HBs HKd HNB HNA).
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
  { rewrite retS_app, retS_dstk. change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app gtr].
    rewrite gtr_train, map_app, (seq_map_shift mA k), !map_map. change (fun i => S (mA (S i))) with HB.
    cbn [map]. rewrite <- app_assoc. cbn [app]. rewrite (trainR_app (map HB (seq 0 k)) [h1; G]).
    rewrite (trainR_app (map HB (seq 0 k)) [h1]). reflexivity. }
  rewrite E0.
  eapply evstep_trans; [exact (bhalfF k h1 X1 HX1 HBa HB1 HK1 HN1 HNA)|].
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
Theorem stopovf_fresh p k0 jw1 jw K G g : (1 <= p)%nat ->
  stopB p k0 jw1 jw K G g = true -> kOK p K = true -> roomB p K G g = true ->
  StopOvf p G g (aSZ p K G) (Z.to_nat (gSZ p K G g)).
Proof.
  intros Hp HS HK HR l Kl rr.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & Hi1).
  destruct (kOK_more p K Hp HK) as [Ecw Eq].
  pose proof (stopB_ok p k0 jw1 jw K G g HS HK 2%nat (ls l Kl) rr) as HO.
  unfold roomB in HR. apply Z.leb_le in HR. unfold lifeSZ in HR.
  rewrite blkFast_eq, lin3m3_ovf.cOvN_eq in HR. fold (gB (2 * p + 5) 0) in HR.
  assert (HL5 : (5 <= LpN p)%N) by (destruct p as [|q]; [lia|]; rewrite LpN_S; pose proof (LpN_pos q); lia).
  destruct (e29_stop_ovf p (TsZ p K G + 2) (wFresh (S p)) G 2 g l Kl rr Hp Hw Lw HO HR) as (rho & nE & Ea & Rn).
  exists rho, nE. split.
  - rewrite Ea. unfold aSZ. rewrite Ecw, (absQ_G p _ Hp), Eq. change (Z.of_nat 2) with 2. lia.
  - rewrite ER, <- hc_dts. unfold gSZ, lifeSZ. rewrite blkFast_eq, lin3m3_ovf.cOvN_eq. fold (gB (2 * p + 5) 0). exact Rn.
Qed.
Section Step.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 NA NB : Z) (k : nat).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis Haff : affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true.
Hypothesis Hk1 : (1 <= k)%nat.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation zb := (zB p c gA0 gB0 k).
Notation Gs := (Z.to_N (cUA c + zA p c gA0 gB0 (S k))).
Definition eEnd (h : Z) : Z := 4 * zb + (h - WB p) + cCB c.
Definition FbE (h : Z) : N := Z.to_N (eEnd h - cKd c).
Definition endB (h : Z) : bool := (0 <=? h) && (0 <=? eEnd h + cUB c) && (cKd c <=? eEnd h).
Definition prefB (k0 jw1 jw : nat) (tp : N) : bool :=
  let h1 := Z.of_N tp - 2 in
  let Fb1 := FbE h1 in
  let h2 := aSZ p K Gs - 2 in
  (3 <=? tp)%N && endB h1 && endB h2 &&
  (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) &&
  stopB p k0 jw1 jw K Gs Fb1 && roomB p K Gs Fb1.
Lemma aff_i i : (i < S k)%nat -> affOK p c gA0 gB0 i = true.
Proof using Hp Haff Hk1. intro Hi. apply (affL_ok p c gA0 gB0 Hp (S k) O Haff). lia. Qed.
Lemma end_ok (h : nat) : endB (Z.of_nat h) = true ->
  mOK p (eB p gAn gBn k) h /\ (Kd p <= stepm p (eB p gAn gBn k) h)%Z /\
  stepm p (eB p gAn gBn k) h - Kd p = eEnd (Z.of_nat h) - cKd c.
Proof using Hp HgA HgB HC Haff Hk1.
  unfold endB. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC (S k) aff_i) as HZ.
  destruct (HZ k ltac:(lia)) as [_ EBk].
  destruct (affOK_ok p c gA0 gB0 k (aff_i k ltac:(lia))) as (_ & (B1 & B2 & B3 & _) & _).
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
Theorem memo_step k0 jw1 jw (tp : N) (G : nat) X : prefB k0 jw1 jw tp = true -> Fin X ->
  let h2 := aSZ p K Gs - 2 in
  Barr0 (retS ([2%nat; N.to_nat tp] ++ dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X)) -[tm]->*
  StopCfg p KAc gAn gBn (S k) Gs (FbE h2)
    (WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2)))) *> mk6 *> [S0]^^G *> X).
Proof using All.
  intros HB HX h2. unfold prefB in HB. cbv zeta in HB. fold h2 in HB.
  repeat (apply andb_prop in HB as [HB ?]).
  match goal with H : (3 <=? tp)%N = true |- _ => apply N.leb_le in H; rename H into Htp end.
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC (S k) aff_i) as HZ.
  set (m' := (N.to_nat tp - 3)%nat).
  assert (Etp : N.to_nat tp = (3 + m')%nat) by (unfold m'; lia).
  assert (Eh1 : Z.of_nat (S m') = Z.of_N tp - 2) by (unfold m'; lia).
  assert (HBa : forall i, (i < k)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)).
  { intros i Hi. destruct (HZ i ltac:(lia)) as [_ E1]. destruct (HZ (S i) ltac:(lia)) as [_ E2].
    destruct (affOK_ok p c gA0 gB0 i (aff_i i ltac:(lia))) as (_ & (B1 & B2 & B3 & B4) & _).
    unfold mOK. rewrite <- eB_S, E1, E2, ETB, EUB. auto. }
  destruct (affOK_ok p c gA0 gB0 O (aff_i O ltac:(lia))) as (_ & _ & A5 & A6 & _).
  destruct (HZ O ltac:(lia)) as [_ EB0]. destruct (HZ 1%nat ltac:(lia)) as [EA1 _].
  assert (EHA0 : Z.of_nat (HA p gAn gBn 0) = WB p - cCB c - 3 * zB p c gA0 gB0 0).
  { unfold HA, mB. rewrite mmem_S; rewrite EB0, ECB; unfold muZ; fold (WB p); [reflexivity | exact A5]. }
  assert (EHB0 : Z.of_nat (HB p gAn gBn 0) = WA p - cCA c - 3 * zA p c gA0 gB0 1).
  { unfold HB, mA. rewrite mmem_S; rewrite EA1, ECA; unfold muZ; fold (WA p); [reflexivity | exact A6]. }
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
  { apply (stopovf_fresh p k0 jw1 jw); assumption. }
  pose proof (memo_prefix p Hp KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB MA MB k Gs HSt HBa HNA
                m' G X (aSZ p K Gs) (Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2)))) HX) as W.
  cbv zeta in W. fold h2 in W. rewrite !Ehd, F1, F2 in W.
  unfold FbE in HO |- *.
  rewrite Etp.
  replace ([2%nat; (3 + m')%nat] ++ dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc)
    with (dstk (map (mA p gAn gBn) (seq 0 (S k)) ++ [m']) ++ KAc) by (rewrite dstk_snoc', <- app_assoc; reflexivity).
  apply W; try assumption; (clear - A6 EHB0 H2;lia).
Qed.
End Step.
End lin3e29_m3.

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
Definition tpF15 (e : Z) : Z :=
  15 * (e + cO (4 * p + 11) 0 + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 + Z.of_nat (debc (2 * p + 4)) + lifeSZ p K GsL
        + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 + cKd c - cCB c + WB p - 4 * zB p c gA0 gB0 k + 2)
  + UcR (2 * p + 4) (YgL - 8 * Z.of_nat p - 30) 4.
End TP.
End lin3e65_tp.

Module lin3e65_lock.
Import lin3b1_jump lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e16_child lin3e65_child lin3e65_tp lin3s7_blk lin3e15_psi.
Local Open Scope Z_scope.
Definition KfL (p : nat) : lev :=
  let wf := blkFast (S p) (lin3e0_fastphi.LpF (S p) - 3) in
  Build_lev (Ev wf) (cellsW wf) (Z.to_N ((2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1)) / 3))
            (cellsW (blkFast (2 * p + 4) 0)) (N.of_nat (lin3m3_ovf.cOvN (2 * p + 4))).
Definition tpF15f p c K gA0 gB0 k (e : Z) : Z :=
  15 * (e + cO (4 * p + 11) 0 + lin3e16_chk.U16c (2 * p + 4) 4 + Z.of_nat (debc (2 * p + 4)) + lifeSZ p K (GsL p c gA0 gB0 k)
        + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 + cKd c - cCB c + WB p - 4 * zB p c gA0 gB0 k + 2)
  + UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4.
Lemma tpF15_f p c K gA0 gB0 k e : tpF15 p c K gA0 gB0 k e = tpF15f p c K gA0 gB0 k e.
Proof. unfold tpF15, tpF15f. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4. lia. Qed.
End lin3e65_lock.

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
Theorem stop_child_N p k0 jw1 jw K G g kr k0c j h1 r1 k2 (gs : nat) lb K0 R : (1 <= p)%nat ->
  lin3e29_chain.stopB p k0 jw1 jw K G g = true -> kOK p K = true -> debB (2 * p + 4) = true ->
  let Yz := lin3e29_p4.YgZ p K G g 2 in
  0 <= Yz -> (7 <= g)%N ->
  certF2B (2 * p + 4) (Z.to_N Yz) kr k0c j h1 r1 k2 = true ->
  (debc (2 * p + 4) <= gs)%nat ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 <= Z.of_nat gs ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (Yz - 8 * Z.of_nat p - 30) 4 /\
    3 * (Z.of_nat nf + 3 * Z.of_N sf) =
      3 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) + 3 * nEcE p G + 3 * (Z.of_N g - 4)
      + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103 /\
    Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc (2 * p + 4)) - Uout (2 * p + 4) - Kd (2 * p + 4) - 4 /\
    cfgR (ls lb K0) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> R).
Proof.
  intros Hp HS HK Hdeb Yz HY0 Hg HC Hcg Hroom.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & Hi1).
  destruct (stopB_ok p k0 jw1 jw K G g HS HK 2%nat (ls lb K0) (lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    as (u & nE & Hu & Lu & HE & EZ & EQ & Rn).
  pose proof (stop_value p _ u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p (lin3e29_chain.TsZ p K G + 2)).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (R1 : cfgR (ls lb K0) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) (N.to_nat nE)
      (enc (fst (lin3b1_jump.phiFN (lin3b1_jump.FE (2 * p + 5) lin3t_round.tE) (idx (wEof false u)))))
      (lin3t_round.tc lin3t_round.tE *> [S0]^^(N.to_nat (g - 4)) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R)).
  { rewrite ER, <- hc_dts. exact Rn. }
  assert (LE : length (wEof false u) = (2 * p + 5)%nat) by (rewrite wE_length, Lu; lia).
  pose proof (cE_cellsW (2 * p + 5) _ HE LE) as EcE.
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (2 * p + 5) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  set (c := debc (2 * p + 4)) in *.
  assert (E25 : (2 * p + 5 = S (2 * p + 4))%nat) by lia.
  assert (EY : (Z.of_N (Z.to_N Yz) = psi (FE (S (2 * p + 4)) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S (2 * p + 4)) + 8) + 2)%Z).
  { rewrite Z2N.id by exact HY0. rewrite <- E25, EP. unfold Yz, lin3e29_p4.YgZ. lia. }
  destruct (certF2_dec (2 * p + 4) rho (g - 4) (Z.to_N Yz) kr k0c j h1 r1 k2 Hdeb HC ltac:(rewrite <- E25; (clear - Hg Hlt Hp rho;lia)) ltac:(clear - Hg;lia) EY)
    as (ct & sf & inc & hf & wf & Ech & HSf & EVo).
  fold c in Ech.
  destruct (OSt_facts _ _ _ _ HSf) as (HsL & _).
  destruct (child_UV (2 * p + 4) rho (g - 4) ct _ sf 4 inc c (N.to_nat nE) Ech HsL) as (_ & EU & EN).
  replace (2 * (2 * p + 4) + 3)%nat with (4 * p + 11)%nat in * by (clear;lia).
  assert (HsL' : (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat) by (rewrite LpN_eq in HsL; (clear - HsL;lia)).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout (2 * p + 4) - Kd (2 * p + 4) - 4)).
  exists sf, (N.to_nat inc + N.to_nat nE)%nat, gf.
  split; [exact HsL'|]. split; [|split; [|split]].
  - rewrite EU. f_equal. rewrite Z2N.id in EY by exact HY0. clear - EY Hg Yz rho;lia.
  - rewrite (Vreg_cO (4 * p + 11) _ _ HsL') in EN. rewrite <- E25 in EN. rewrite EcE in EN.
    unfold nEcE. change (Z.of_nat 4) with 4 in EN.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (4 * p + 11) 0) in *.
    set (FFv := FF (2 * p + 4)) in *. set (aq := absQ (6 * LpN p - 4) (dtsN p)) in *.
    set (cwv := cellsW (wFresh (S p))) in *. set (cwe := cellsW (wEof false u)) in *.
    clearbody UU CO FFv aq cwv cwe. clear - EN EQ Hg. lia.
  - unfold gf; (clear - Hg Hroom c;lia).
  - eapply progress_trans; [exact R1|].
    rewrite WOv_D7, E25.
    replace gs with (c + (gs - c))%nat at 1 by (clear - Hcg Hg Hp c;lia).
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run (2 * p + 4) rho (g - 4) ct (4 * p + 11) sf 4 inc c lb K0 (N.to_nat nE) (gs - c) gf R Ech); unfold gf; (clear - Hcg Hg Hp Hroom c;lia).
Qed.
Definition N15 p c K gA0 gB0 k : Z :=
  UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * nEcE p (GsL p c gA0 gB0 k) + 3 * (Z.of_N (Fb2L p c K gA0 gB0 k) - 4) + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103).
Theorem pre_child p c K gA0 gB0 NA NB k (KAc KBc : list nat) k0 jw1 jw (t : N) j0 j1 j2 kr k0c j h1 r1 k2 (G : nat) X :
  (1 <= p)%nat -> 0 <= gA0 -> 0 <= gB0 -> cstOK p c = true -> kOK p K = true ->
  affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true -> (1 <= k)%nat ->
  Forall (le 2%nat) KAc -> Forall (le 2%nat) KBc ->
  MemoAf p KAc KBc (Z.to_nat gA0) (Z.to_nat NA) -> MemoBf p KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NB) ->
  prefB p c K gA0 gB0 NA NB k k0 jw1 jw t = true -> Fin X ->
  lin3e29_chain.stopB p j0 j1 j2 K (GsL p c gA0 gB0 k) (Fb2L p c K gA0 gB0 k) = true -> debB (2 * p + 4) = true ->
  0 <= YgL p c K gA0 gB0 k -> (7 <= Fb2L p c K gA0 gB0 k)%N ->
  certF2B (2 * p + 4) (Z.to_N (YgL p c K gA0 gB0 k)) kr k0c j h1 r1 k2 = true ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) =
      UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4 /\
    15 * (Z.of_nat gf - UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) = 15 * Z.of_N t - tpF15 p c K gA0 gB0 k 0 /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15 p c K gA0 gB0 k /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X))
    -[tm]->+
    cfgR (ls 0inf (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA)) nf
      (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros Hp HgA HgB HC HK Haff Hk1 HKA HKB MA MB HP HX HS Hdeb HY0 HF7 HCt Hroom Hcg.
  pose proof (memo_step p c K gA0 gB0 NA NB k Hp HgA HgB HC HK Haff Hk1 KAc KBc HKA HKB MA MB k0 jw1 jw t G X HP HX) as R1.
  cbv zeta in R1. fold (GsL p c gA0 gB0 k) in R1. fold (Fb2L p c K gA0 gB0 k) in R1.
  set (Gs := GsL p c gA0 gB0 k) in *. set (Fb2 := Fb2L p c K gA0 gB0 k) in *.
  set (g1z := gSZ p K Gs (FbE p c gA0 gB0 k (Z.of_N t - 2))) in *.
  unfold StopCfg in R1.
  destruct (stop_child_N p j0 j1 j2 K Gs Fb2 kr k0c j h1 r1 k2 (Z.to_nat g1z) 0inf
              (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA) (mk6 *> [S0]^^G *> X)
              Hp HS HK Hdeb HY0 HF7 HCt ltac:(lia) ltac:(lia)) as (sf & nf & gf & HsL & EU & EN & Egf & R2).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact EU|]. split; [|split].
  - unfold prefB in HP. cbv zeta in HP. repeat (apply andb_prop in HP as [HP ?]).
    match goal with H : endB _ _ _ _ _ (Z.of_N t - 2) = true |- _ => rename H into HE1 end.
    unfold endB in HE1. repeat (apply andb_prop in HE1 as [HE1 ?]).
    repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    assert (Eg1 : Z.of_nat (Z.to_nat g1z) = g1z) by lia. rewrite Eg1 in Egf.
    unfold g1z, gSZ in Egf. unfold FbE in Egf. rewrite Z2N.id in Egf by lia. unfold eEnd in Egf.
    unfold tpF15. fold Gs. unfold YgL. fold Gs Fb2.
    unfold YgL in EU. fold Gs Fb2 in EU.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YgZ p K Gs Fb2 2 - 8 * Z.of_nat p - 30) 4) in *.
    clearbody UU RR. lia.
  - unfold N15. fold Gs Fb2. unfold YgL in EU |- *. fold Gs Fb2 in EU |- *.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YgZ p K Gs Fb2 2 - 8 * Z.of_nat p - 30) 4) in *.
    set (FFv := FF (2 * p + 4)) in *. set (ne := nEcE p Gs) in *.
    clearbody UU RR FFv ne. clear - EU EN. lia.
  - eapply evstep_progress_trans; [exact R1|]. exact R2.
Qed.
Lemma retS_two (x : nat) (Sk : list nat) v : retS (2%nat :: x :: Sk) v = retS Sk ([S0]^^(x - 2) *> mk6 *> v).
Proof. reflexivity. Qed.
End lin3e67_pre.

Module lin3e67_alg.
Import lin3b1_jump lin3d25_comp lin3d27_death lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first
 lin3e29_chain lin3e29_m3 lin3e65_child lin3e65_tp lin3e67_pre.
Local Open Scope Z_scope.
Definition LkC (p : nat) (c : cst) (K : lev) : Z :=
  3 * (2 * Z.of_N (cwF K) + 2 * cUA c - 2 * WA p + 2 * cCA c - 2 * cKd c + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N (6 * LpN p + qKv K)
       - Z.of_N (cellsW (blkFast (2 * p + 5) 0)) - cO (4 * p + 11) 0 - Uout (2 * p + 4) - Kd (2 * p + 4)
       - Z.of_nat (debc (2 * p + 4)) - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)))
  + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 262.
Theorem lock_alg p c K gA0 gB0 k : (1 <= p)%nat -> kOK p K = true ->
  0 <= cUA c + zA p c gA0 gB0 (S k) ->
  cKd c <= eEnd p c gA0 gB0 k (aSZ p K (GsL p c gA0 gB0 k) - 2) ->
  N15 p c K gA0 gB0 k - tpF15 p c K gA0 gB0 k 0 = 5 * (LkC p c K + 6 * IZ c gA0 gB0).
Proof.
  intros Hp HK HG HF.
  destruct (kOK_more p K Hp HK) as [Ecw _].
  pose proof (cb_inv p c gA0 gB0 k) as EI. pose proof (zA_S p c gA0 gB0 k) as ES. unfold stA in ES.
  unfold N15, tpF15, nEcE, LkC. rewrite Ecw.
  set (RR := UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4).
  unfold Fb2L, FbE. rewrite Z2N.id by lia.
  unfold eEnd in HF |- *. unfold aSZ in HF |- *. unfold lifeSZ.
  assert (EG : Z.of_N (GsL p c gA0 gB0 k) = cUA c + zA p c gA0 gB0 (S k)) by (unfold GsL; lia).
  rewrite EG in *.
  set (ev := EvES p (lin3e29_chain.TsZ p K (GsL p c gA0 gB0 k) + 2)) in *.
  set (za := zA p c gA0 gB0 (S k)) in *. set (zb := zB p c gA0 gB0 k) in *. set (za0 := zA p c gA0 gB0 k) in *.
  set (aq := absQ (6 * LpN p - 4) (dtsN p)). set (cb := cellsW (blkFast (2 * p + 5) 0)).
  set (FFv := FF (2 * p + 4)). set (co := cO (4 * p + 11) 0). set (q6 := (6 * LpN p + qKv K)%N) in *.
  clearbody RR ev za zb za0 aq cb FFv co q6. clear HF EG. lia.
Qed.
End lin3e67_alg.
