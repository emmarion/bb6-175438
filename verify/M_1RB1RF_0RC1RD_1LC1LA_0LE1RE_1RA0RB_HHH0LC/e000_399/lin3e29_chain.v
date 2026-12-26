From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3d32_climb lin3d44_partial.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_train lin3d28_dd lin3d31_child lin3s7_blk lin3e17_abs lin3e17_val lin3e19_can lin3e19_cert lin3e13_turn lin3e21_chk lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e25_stop lin3e29_stop lin3e29_first.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  destruct (fresh_reg (S p) ltac:(lia)) as (_ & Hw & Lw & Hi1).
  set (T := TsZ p K G) in *. set (y := Z.to_N T - 2 * p4 (S p)) in *.
  assert (ET : Z.of_N (y + 2 * p4 (S p)) = T) by (unfold y; lia).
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
  assert (Ecnt : Z.to_nat (cntZ p K G g) = cnt) by (unfold cntZ; change (Z.of_nat 2) with 2%Z in Ec; lia).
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
