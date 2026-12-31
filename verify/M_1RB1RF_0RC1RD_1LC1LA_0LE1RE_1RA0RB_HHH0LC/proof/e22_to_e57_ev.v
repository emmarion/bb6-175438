(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e35_to_e702_origin.
From L3 Require lin3d38_level0.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_e24_law_p1 d25_to_s5_absorb
 d27_to_s14_ffast e12_to_e12_place e15_to_e17_bval e17_to_e54_endl e22_aend_to_aend e9_to_e16_pi one_fall r2_to_r6_sym r_to_t_count
 lin3c1_entry d0_to_e18_cycle one_marker.
From L3 Require lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e22_fam.
Import lin3e82_word lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d28_dd lin3r20_round lin3s7_blk lin3e9_unit lin3e15_psi
 lin3e17_law lin3m2_ahalf lin3e22_climb lin3e22_aend.
Local Open Scope N_scope.
(* The price of a fresh register of M letters behind the gap G. Its head digit is 0, which stands one bank above the digit 1. *)
Definition freshPrice (M : nat) (G : N) : Z := (Ew (wFresh M) + 4 ^ Z.of_nat (S M) - Z.of_N (G - 2))%Z.
(* A visit of the counter at x has the price x + 6 4^(p+1). *)
Definition EvEOf (p : nat) (x : N) : Z := exitV p (S p) (Z.of_N x + 6 * 4 ^ Z.of_nat (S p)).
Lemma EvEOf_15 p x : (15 * EvEOf p x = 7936 * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76)%Z.
Proof.
  unfold EvEOf. rewrite exitV_15, N2Z.inj_add, N2Z.inj_mul, lin3e19_can.p4_NZ, (p16 p).
  replace (Z.of_nat (S (S p + p))) with (Z.of_nat p + Z.of_nat p + 2)%Z by lia. rewrite !Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Lemma EvEOf_le p x : (EvEOf p x <= 530 * 16 ^ Z.of_nat p)%Z.
Proof.
  pose proof (EvEOf_15 p x). pose proof (Z.pow_pos_nonneg 16 (Z.of_nat p) ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_nonneg_nonneg (4 ^ Z.of_nat p) (Z.of_N (x + 2 * p4 (S p))) ltac:(apply Z.pow_nonneg; lia) ltac:(lia)). lia.
Qed.
Definition aOf (p : nat) (x G : N) : Z :=
  (EvEOf p x + 2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (qK (p - 1)) + 4 * Z.of_nat p + 24)%Z.
Definition lifeOf (p : nat) (x : N) : Z :=
  (EvEOf p x + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gB (2 * p + 4) 0))%Z.
Definition gOf (p : nat) (x g : N) : Z := (Z.of_N g - 4 - lifeOf p x - Z.of_nat (lin3m2_ahalf.cOv (2 * p + 4)))%Z.
Lemma lifeOf_pos p x : x < 2 * p4 (S p) -> (0 <= lifeOf p x)%Z.
Proof.
  intro H. enough (0 <= EvEOf p x)%Z by (unfold lifeOf; lia). pose proof (EvEOf_15 p x) as V.
  assert (E : (Z.of_N (p4 (S p)) = 4 * 4 ^ Z.of_nat p)%Z) by (rewrite pow4_S, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z; reflexivity).
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(lia) ltac:(lia)) as P. rewrite (p16 p), N2Z.inj_add, N2Z.inj_mul, E in V.
  assert (Z.of_N x < 8 * 4 ^ Z.of_nat p)%Z by lia. nia.
Qed.
(* A pass stops after a cost of a, and the free gap left in front of the new register is g'. *)
Definition OffOvf (M : nat) (Hs : list nat) (PE : nat) (G g : N) (a : Z) (g' : nat) : Prop := forall l K rr,
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) 2 (enc (phiO M (lin3d44_partial.fresh M)))
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR Hs (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3t_round.CHr l K (repeat Tp (S (3 + (3 * rho + nE)))) (WOv PE *> [S0]^^g' *> rr).
Definition FreshRun (p : nat) (x G g : N) : Prop :=
  OffOvf (S p) (dts p) (2 * p + 4) G g (aOf p x G) (Z.to_nat (gOf p x g)).
Definition freshE M p G g PE V B :=
  forall l rr, atRegisterE PE g V B l rr
    (cfgR l 2 (enc (phiO M (lin3d44_partial.fresh M)))
      (tc t1 *> [S0]^^(N.to_nat G) *> train Long p (N.to_nat g) rr)).
(* A landing register that finds room for its whole life overflows. *)
Lemma fresh_ovf M p G g PE V B : freshE M p G g PE V B ->
  let room := (Z.of_N g - 4 - (V + 2 * Z.of_nat PE + Z.of_N (gB PE 0)) - Z.of_nat (lin3m2_ahalf.cOv PE))%Z in
  (0 <= room)%Z -> OffOvf M (dts p) PE G g (V + 2 * Z.of_nat PE + B + 12) (Z.to_nat room).
Proof.
  intros H room HR l K rr. unfold room in *. exact (registerE_ovf _ _ _ _ _ _ _ _ (H (ls l K) rr) ltac:(lia)).
Qed.
Section Cross.
Import lin3e17_any lin3e9_unit one_fall.
Local Open Scope Z_scope.
Local Notation q4 n := (4 ^ Z.of_nat n).
(* THE CROSSING. A fresh register falls through a train as soon as its price is even and at least 8/15 of the train. No digit of the price is read.
   If the gap is 0 modulo 4, the first marker adds the digit C instead of Dp, and the price goes on by the same rule. *)
Definition crosses (q M : nat) (G : N) : Prop := (11 <= q)%nat /\ (1 <= M <= q + 3)%nat /\ (6 <= G)%N /\
  Z.even (freshPrice M G) = true /\ 8 * q4 q <= 15 * freshPrice M G.
Theorem fresh_cross q M G g : crosses q M G ->
  freshE M q G g (M + q + 3)%nat (exitV q M (freshPrice M G)) (2 + Z.of_N (cellsW (wFresh M)) + Z.of_N (G + 4 + qK (q - 1))).
Proof.
  intros (QM & MQ & HG & Even & Low) l rr.
  destruct (fresh_word M ltac:(lia)) as (EF & Kw & _ & Lw & _).
  assert (R0 : Reg M true (wFresh M) G (freshPrice M G)) by (split; [exact Kw|split; [exact Lw|split; [exact HG|reflexivity]]]).
  assert (Even2 : (2 | freshPrice M G)) by (apply Zeven_bool_iff, Zeven_ex in Even as [x E]; exists x; lia).
  destruct (proj1 (long_fall q M true (wFresh M) G (freshPrice M G) QM MQ Even2 Low R0)) as (W & c & K & L & Fee & V & Run).
  destruct (Run 2%nat) as (m & C & Path). exists W, m, c. split; [exact K|]. split; [exact L|]. split; [lia|]. split; [exact V|]. split; [cbn [hdd] in C; lia|].
  unfold lin3d44_partial.fresh. rewrite EF. exact (Path g l rr).
Qed.
Lemma ordinary_register p x G g : (11 <= p)%nat -> (6 <= G)%N -> N.even x = true ->
  Ew (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)) ->
  freshE (S p) p G g (2 * p + 4)%nat (EvEOf p x) (2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N (G + 4 + qK (p - 1))).
Proof.
  intros P11 HG Even ET. pose proof (lin3e19_can.p4_NZ (S p)) as PZ. pose proof (q4_pos p) as Qp. pose proof (q4S p) as QS.
  assert (P : freshPrice (S p) G = Z.of_N x + 6 * q4 (S p)) by (unfold freshPrice; rewrite (q4S (S p)); lia).
  apply N.even_spec in Even as [y ->].
  assert (C : crosses p (S p) G).
  { split; [lia|]. split; [lia|]. split; [exact HG|]. rewrite P. split; [|lia].
    replace (Z.of_N (2 * y) + 6 * q4 (S p)) with (0 + 2 * (Z.of_N y + 3 * q4 (S p))) by lia. rewrite Z.even_add_mul_2. reflexivity. }
  pose proof (fresh_cross p (S p) G g C) as F. rewrite P in F.
  replace (S p + p + 3)%nat with (2 * p + 4)%nat in F by lia. exact F.
Qed.
End Cross.
Lemma fresh_of p x G g : (11 <= p)%nat -> x < 2 * p4 (S p) -> N.even x = true -> 6 <= G ->
  (Ew (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> (0 <= gOf p x g)%Z -> FreshRun p x G g.
Proof.
  intros Hp Hx Even HG ET Hroom l K rr. pose proof (lifeOf_pos p x Hx).
  pose proof (ordinary_register p x G g Hp HG Even ET (ls l K) rr) as Hit.
  unfold gOf, lifeOf in *. destruct (registerE_ovf _ _ _ _ _ _ _ _ Hit ltac:(lia)) as (rho & n & A & R).
  exists rho,n. split; [rewrite A;unfold aOf;lia|exact R].
Qed.
Section Orbit.
Variables (x0 D : N).
Hypothesis HD : D <= 15 * x0.
Fixpoint xs (j : nat) : N := match j with O => x0 | S j' => 16 * xs j' - D end.
Lemma xs_inv j : 15 * xs j = D + 16 ^ N.of_nat j * (15 * x0 - D).
Proof.
  induction j as [|j IH]; [cbn [xs N.of_nat]; rewrite N.pow_0_r; lia|].
  cbn [xs]. rewrite Nat2N.inj_succ, N.pow_succ_r'. set (a := 16 ^ N.of_nat j) in *. set (d := 15 * x0 - D) in *.
  set (ad := a * d) in *. replace (16 * a * d) with (16 * ad) by (unfold ad; lia). lia.
Qed.
End Orbit.
End lin3e22_fam.

Module lin3e22_stop.
Import lin3e82_word lin3s7_blk lin3e15_psi lin3e19_can lin3e22_climb lin3e22_fam.
Local Open Scope N_scope.
Definition cKap (k : nat) : N := 348 + 120 * p4 k.
Definition DKap (k : nat) : N := 80 * p4 k - 8.
Definition x0Kap (k : nat) : N := (68 + 40 * p4 k) / 3.
Lemma p4_mod3 k : exists m, p4 k = 3 * m + 1.
Proof.
  induction k as [|k [m IH]]; [exists 0; reflexivity|]. exists (4 * m + 1). rewrite pow4_S, IH. lia.
Qed.
Lemma x0Kap_15 k : 15 * x0Kap k = cKap k + DKap k.
Proof.
  unfold x0Kap, cKap, DKap. destruct (p4_mod3 k) as [m ->].
  replace (68 + 40 * (3 * m + 1)) with ((36 + 40 * m) * 3) by lia. rewrite N.div_mul by lia. lia.
Qed.
Lemma DKap_le k : DKap k <= 15 * x0Kap k.
Proof. rewrite x0Kap_15. lia. Qed.
Theorem xs_closed k j : 15 * xs (x0Kap k) (DKap k) j = cKap k * 16 ^ N.of_nat j + DKap k.
Proof.
  rewrite (xs_inv _ _ (DKap_le k) j), x0Kap_15. replace (cKap k + DKap k - DKap k) with (cKap k) by lia. lia.
Qed.
Lemma p16_p4 j : 16 ^ N.of_nat j = p4 (2 * j).
Proof. rewrite Nat2N.inj_mul, N.pow_mul_r. reflexivity. Qed.
Theorem stop_below k P j : (1 <= k)%nat -> (2 * j + k + 2 <= P)%nat -> xs (x0Kap k) (DKap k) j < 2 * p4 P.
Proof.
  intros Hk Hle. pose proof (xs_closed k j) as E. rewrite p16_p4 in E. unfold cKap, DKap in *.
  assert (EKJ : p4 k * p4 (2 * j) = p4 (k + 2 * j)) by (rewrite p4_add; reflexivity).
  assert (EP : p4 P = 16 * p4 (P - 2)).
  { replace P with (S (S (P - 2))) at 1 by lia. rewrite !pow4_S. lia. }
  pose proof (lin3e19_can.p4_mono (k + 2 * j) (P - 2) ltac:(lia)) as B1.
  pose proof (lin3e19_can.p4_mono (S (2 * j)) (P - 2) ltac:(lia)) as B2. rewrite pow4_S in B2.
  pose proof (lin3e19_can.p4_mono k (P - 2) ltac:(lia)) as B3. lia.
Qed.
Lemma xs_even k j : N.even (xs (x0Kap k) (DKap k) j) = true.
Proof.
  pose proof (xs_closed k j) as E. set (X := xs (x0Kap k) (DKap k) j) in *. clearbody X. unfold cKap, DKap in E.
  replace ((348 + 120 * p4 k) * 16 ^ N.of_nat j) with (2 * ((174 + 60 * p4 k) * 16 ^ N.of_nat j)) in E by ring. apply N.even_spec. exists (X / 2). lia.
Qed.
Theorem counter_all p kap : (11 <= p)%nat -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  forall j, (2 * j + kap + 2 <= S p)%nat -> forall G g, 6 <= G ->
  (Ew (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (xs (x0Kap kap) (DKap kap) j + 2 * p4 (S p)))%Z ->
  (0 <= gOf p (xs (x0Kap kap) (DKap kap) j) g)%Z -> FreshRun p (xs (x0Kap kap) (DKap kap) j) G g.
Proof.
  intros P Hk HP j Hj G g HG. exact (fresh_of p _ G g P (stop_below kap (S p) j Hk Hj) (xs_even kap j) HG).
Qed.
End lin3e22_stop.

Module lin3e23_body.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d16_comp lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend
 lin3d38_level0 lin3e22_fam lin3e12_fall.
Notation retS := lin3s3_ret.returned.
Section Walk.
Variable Q : nat.
Hypothesis HQ : 1 <= Q.
Definition mOK (e : Z) (H : nat) : Prop :=
  (e <= - Tthr Q - Z.of_nat Q - 4)%Z /\ Z.even e = true /\ (0 <= Uout Q + e)%Z /\ (0 <= stepm Q e H + Uout Q)%Z.
Fixpoint wOK (e : Z) (Hs : list nat) : Prop :=
  match Hs with [] => True | H :: Hs' => mOK e H /\ wOK (stepm Q e H) Hs' end.
Fixpoint wEnd (e : Z) (Hs : list nat) : Z := match Hs with [] => e | H :: Hs' => wEnd (stepm Q e H) Hs' end.
Fixpoint wMs (e : Z) (Hs : list nat) : list nat :=
  match Hs with [] => [] | H :: Hs' => lin3s2_train.mmem Q e :: wMs (stepm Q e H) Hs' end.
Lemma walk_run Hs : forall e l0 r, wOK e Hs ->
  cfgR l0 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + e)) *> trainR Hs r) -[tm]->*
  cfgR (ls l0 (dstk (wMs e Hs))) 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + wEnd e Hs)) *> r).
Proof.
  induction Hs as [|H Hs IH]; intros e l0 r HO; [apply evstep_refl|].
  destruct HO as ((H1 & H2 & H3 & H4) & HO').
  cbn [trainR wMs wEnd]. eapply evstep_trans.
  - apply progress_evstep. exact (one_marker.comp1 Q l0 e H (trainR Hs r) HQ H1 H2 H3 H4).
  - cbn [dstk]. rewrite lin3w_wipe.ls_append. apply IH. exact HO'.
Qed.
Variables (e : nat -> Z) (H : nat -> nat).
Hypothesis He : forall i, e (S i) = stepm Q (e i) (H i).
Lemma wEnd_seq n : forall k T, wEnd (e k) (map H (seq k n) ++ T) = wEnd (e (k + n)) T.
Proof.
  induction n as [|n IH]; intros k T; [rewrite Nat.add_0_r; reflexivity|].
  cbn [seq map app wEnd]. rewrite <- He, IH. replace (k + S n) with (S k + n) by lia. reflexivity.
Qed.
Lemma wMs_seq n : forall k T,
  wMs (e k) (map H (seq k n) ++ T) = map (fun i => lin3s2_train.mmem Q (e i)) (seq k n) ++ wMs (e (k + n)) T.
Proof.
  induction n as [|n IH]; intros k T; [rewrite Nat.add_0_r; reflexivity|].
  cbn [seq map app wMs]. rewrite <- He, IH. replace (k + S n) with (S k + n) by lia. reflexivity.
Qed.
Lemma wOK_seq n : forall k T, (forall i, k <= i < k + n -> mOK (e i) (H i)) -> wOK (e (k + n)) T ->
  wOK (e k) (map H (seq k n) ++ T).
Proof.
  induction n as [|n IH]; intros k T HA HT; [rewrite Nat.add_0_r in HT; exact HT|].
  cbn [seq map app wOK]. split; [apply HA; lia|]. rewrite <- He. apply IH.
  - intros i Hi. apply HA. lia.
  - replace (S k + n) with (k + S n) by lia. exact HT.
Qed.
End Walk.
Section WalkSeq.
Variable Q : nat.
Hypothesis HQ : 1 <= Q.
Variables (e : nat -> Z) (H : nat -> nat).
Hypothesis He : forall i, e (S i) = stepm Q (e i) (H i).
Lemma walk_seq k h l0 r : (forall i, i < k -> mOK Q (e i) (H i)) -> mOK Q (e k) h ->
  cfgR l0 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + e 0)) *> trainR (map H (seq 0 k) ++ [h]) r) -[tm]->*
  cfgR (ls l0 (dstk (map (fun i => lin3s2_train.mmem Q (e i)) (seq 0 (S k))))) 2 (enc (phiO Q (2 * Lp Q - 2)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout Q + stepm Q (e k) h)) *> r).
Proof.
  intros HA Hh.
  pose proof (walk_run Q HQ (map H (seq 0 k) ++ [h]) (e 0) l0 r) as W.
  rewrite (wEnd_seq Q HQ e H He k 0 [h]), (wMs_seq Q HQ e H He k 0 [h]) in W. cbn [Nat.add wEnd wMs] in W.
  rewrite seq_S, map_app. cbn [Nat.add map]. apply W.
  apply (wOK_seq Q HQ e H He k 0 [h]).
  - intros i Hi. apply HA. lia.
  - cbn [Nat.add wOK]. split; [exact Hh | exact I].
Qed.
End WalkSeq.
(* A row of blanks at the left end returns through the stack K. *)
Lemma back K n X : Forall (le 2) K ->
  lin3t_round.CHr 0inf (K ++ KA) (repeat Tp (S n)) X -[tm]->+ Barr0 (retS K ([S0]^^n *> X)).
Proof.
  intro HK. pose proof (lin3d38_level0.leftend_ret_frame K (repeat Tp (S n)) X HK eq_refl) as R.
  rewrite lin3e13_turn.rs_tl0_rep in R. exact R.
Qed.
Lemma ret_dstk K m0 Ms n X :
  retS (dstk (m0 :: Ms) ++ K) ([S0]^^n *> X) = retS K ([S0]^^(S m0) *> trainR (map S Ms ++ [n]) X).
Proof. rewrite lin3s3_ret.returned_app, lin3d31_child.returned_gap. reflexivity. Qed.
(* A register whose gap exceeds the free width falls to the left end. *)
Lemma fall p K G y R : Forall (le 2) K -> Z.of_nat G = (Uout p + y)%Z -> (Kd p <= y)%Z ->
  cfgR (ls 0inf (K ++ KA)) 2 (enc (phiO p (2 * Lp p - 2))) (tc t1 *> [S0]^^G *> R) -[tm]->+
  Barr0 (retS K (openTrain Long p (Z.to_nat (y - Kd p)) R)).
Proof.
  intros HK HG HD.
  eapply progress_trans; [apply (free_fall t1 p _ G (Z.to_nat (y - Kd p)) R (or_intror eq_refl)); lia|].
  exact (lin3d38_level0.leftend_ret_frame K [Tp] _ HK eq_refl).
Qed.
(* A fresh register leaves one pair of digits and is fresh again, one size smaller. *)
Lemma drop_fresh q l G g r y : Z.of_nat G = (Uout (S q) + Kturn q + y)%Z -> Z.of_nat g = (Uout q + y)%Z ->
  cfgR l 2 (enc (phiO (S q) (2 * Lp (S q) - 2))) (tc t1 *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l (dstk [6 * Lp (S q) - 1])) 2 (enc (phiO q (2 * Lp q - 2))) (tc t1 *> [S0]^^g *> r).
Proof.
  intros EG Eg. pose proof (Lp_pos (S q)) as L. cbn [dstk app].
  replace (3 + (6 * Lp (S q) - 1)) with (6 + 3 * (2 * Lp (S q) - 2) + 2) by lia.
  pose proof (drop_O t1 (S q) (2 * Lp (S q) - 2) 2 G g l r (or_intror eq_refl) ltac:(lia) ltac:(lia)) as R.
  replace (S q - 1) with q in R by lia. apply R.
  pose proof (Bgap_eq q). pose proof (Bgap_eq (S q)). pose proof (Bgap_Kd q). pose proof (Bgap_Kd (S q)).
  cbn [Kd Lp] in *. lia.
Qed.
(* When one block is left, the register first drops one size and reads that block. Then it falls. *)
Lemma fall_even p K G H e' st R : lin3m3_beven.Beven p G H e' st -> Forall (le 2) K ->
  cfgR (ls 0inf (K ++ KA)) 2 (enc (phiO p (2 * Lp p - 2))) (tc t1 *> [S0]^^(N.to_nat G) *> trainR [N.to_nat H] R) -[tm]->+
  Barr0 (retS K ([S0]^^(6 * Lp p) *> trainR [S (lin3s2_train.mmem (p - 1) e')]
    (train Long p (Z.to_nat (st - Kd (p - 1))) R))).
Proof.
  intros (H3 & Ee & Room & Hc & Hev & Est & Hh & HKd) HK.
  destruct p as [|[|q]]; [lia|lia|]. replace (S (S q) - 1) with (S q) in * by lia.
  rewrite lin3s2_train.pw2_eq in *.
  assert (Es : st = stepm (S q) e' (N.to_nat H)) by (rewrite Est, stepm_eq; unfold lin3s2_train.stepZ; rewrite N_nat_Z; lia).
  clear Est. subst st.
  eapply evstep_progress_trans.
  { apply (drop_fresh (S q) _ _ (Z.to_nat (Uout (S q) + e')) _ e'); lia. }
  eapply progress_trans; [exact (one_marker.comp1 (S q) _ e' (N.to_nat H) R ltac:(lia) Hc Hev ltac:(lia) Hh)|].
  set (m := 6 * Lp (S (S q)) - 1). set (m1 := lin3s2_train.mmem (S q) e').
  pose proof (fall (S q) (dstk [m; m1] ++ K) (Z.to_nat (Uout (S q) + stepm (S q) e' (N.to_nat H))) (stepm (S q) e' (N.to_nat H)) R) as F.
  unfold openTrain in F. rewrite ret_dstk in F. replace (S m) with (6 * Lp (S (S q))) in F by (pose proof (Lp_pos (S (S q))); unfold m; lia).
  apply F; [|lia|exact HKd]. apply Forall_app. split; [apply dstk_ge2|exact HK].
Qed.
Section Body.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc:list nat) (gA0 gB0 NA:nat).
Definition eA0 : Z := (Z.of_nat gA0 - Uout (S p))%Z.
Definition eB0 : Z := (Z.of_nat gB0 - Uout p)%Z.
Fixpoint eAB (i : nat) : Z * Z :=
  match i with
  | O => (eA0, eB0)
  | S i' => let a' := stepm (S p) (fst (eAB i')) (S (lin3s2_train.mmem p (snd (eAB i')))) in
            (a', stepm p (snd (eAB i')) (S (lin3s2_train.mmem (S p) a')))
  end.
Definition eA (i : nat) : Z := fst (eAB i).
Definition eB (i : nat) : Z := snd (eAB i).
Definition mA (i : nat) : nat := lin3s2_train.mmem (S p) (eA i).
Definition mB (i : nat) : nat := lin3s2_train.mmem p (eB i).
Definition HA (i : nat) : nat := S (mB i).
Definition HB (i : nat) : nat := S (mA (S i)).
Lemma eA_S i : eA (S i) = stepm (S p) (eA i) (HA i).
Proof. reflexivity. Qed.
Lemma eB_S i : eB (S i) = stepm p (eB i) (HB i).
Proof. reflexivity. Qed.
Definition gd : nat := 6 * Lp p.
(* Visit k reads over the A stack with one mark for each earlier visit. The register of p+1 letters stands in front of its
   whole train, at the gap eA k. *)
Definition visK (k : nat) : list nat := dstk (map mA (seq 0 k)) ++ KAc.
Definition visG (k : nat) : N := Z.to_N (Uout (S p) + eA k).
Definition SA (k : nat) (Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (visK k ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat (visG k)) *> train Long (S p) (N.to_nat Fb) R).
(* A visit may take any part of the blanks in front of it as its own; the others belong to the tape behind it. *)
Lemma SA_split k f g R : SA k (f + N.of_nat g) R = SA k f ([S0]^^g *> R).
Proof. unfold SA. rewrite N2Nat.inj_add, Nat2N.id, train_zeros. reflexivity. Qed.
(* What a row of h blanks in front of this stack becomes over the B stack: every blank over the last mark goes into the gap. *)
Definition eT (k h : nat) : Z := (eB k + Z.of_nat h - Z.of_nat (S (mA k)))%Z.
Lemma eT_S k h : eT (S k) h = stepm p (eB k) h.
Proof. unfold eT. rewrite eB_S, !stepm_eq. unfold HB. clear. lia. Qed.
Definition eAend (k : nat) : Z := stepm (S p) (eA k) gd.
Definition GN (k : nat) : N := Z.to_N (Uout (S p) + eAend k).
Definition n3 (k : nat) (x : N) : nat := Z.to_nat (aOf p x (GN k) - 2).
Definition eBend (k : nat) (x : N) : Z := eT (S k) (n3 k x).
Definition FbN (k : nat) (x : N) : N := Z.to_N (eBend k x - Kd p).
Record CycOK (k : nat) (x Fb : N) : Prop := {
  cA_aff : forall i, i < S k -> mOK (S p) (eA i) (HA i);
  cA_sp : mOK (S p) (eA k) gd;
  cFresh : FreshRun p x (GN k) Fb;
  cB_aff : forall i, i < S k -> mOK p (eB i) (HB i);
  cKd : (Kd p <= eBend k x)%Z;
  cNA : NA <= HA 0 }.
Lemma gA0_eq : gA0 = Z.to_nat (Uout (S p) + eA 0).
Proof. change (eA 0) with eA0. unfold eA0. lia. Qed.
Lemma gB0_eq : gB0 = Z.to_nat (Uout p + eB 0).
Proof. change (eB 0) with eB0. unfold eB0. lia. Qed.
Lemma seq_map_shift (f : nat -> nat) k : map f (seq 1 k) = map (fun i => f (S i)) (seq 0 k).
Proof. rewrite <- seq_shift, map_map. reflexivity. Qed.
End Body.
End lin3e23_body.

Module lin3e23_seq.
Import lin3s7_blk lin3e35_kap lin3b1_jump lin3e35_cst lin3d25_comp lin3d25_train lin3d27_death lin3e15_psi lin3e22_fam lin3e22_stop lin3e23_body.
Local Open Scope Z_scope.
Notation p4 k := (4 ^ N.of_nat k)%N.
(* The three constants of a width, in the closed form that computes. *)
Definition topCells (c : N) (P : nat) : Z := Z.of_N (cellsW (lin3e1b_fastphi2.blkW2 P (LpN P - c))).
Definition UoutC (P : nat) : Z := 6 * Z.of_N (LpN P) - 4 + topCells 1 P - topCells 3 P.
Definition cAC (P : nat) : Z := 6 * Z.of_nat P + 8 + 3 * topCells 1 P.
Definition KdC (P : nat) : Z := 2 * Z.of_N (LpN P) - 2 * Z.of_nat P + 2 - topCells 1 P.
Lemma topCells_eq c P : topCells c P = Z.of_N (kapG c P).
Proof. unfold topCells. rewrite lin3e1b_fastphi2.blkW2_eq. reflexivity. Qed.
Lemma consts P : (1 <= P)%nat -> Uout P = UoutC P /\ cA P = cAC P /\ Kd P = KdC P.
Proof. intro H. unfold UoutC, cAC, KdC. rewrite !topCells_eq. exact (conj (Uout_gen P H) (conj (cA_gen P) (Kd_gen P))). Qed.
Lemma mmem_S Q e : 1 <= 2 ^ muZ Q - cA Q - 3 * e ->
  Z.of_nat (S (lin3s2_train.mmem Q e)) = 2 ^ muZ Q - cA Q - 3 * e.
Proof. unfold lin3s2_train.mmem. intro H. lia. Qed.
Section Seq.
Variables (p : nat) (kap : nat) (gA0 gB0 : Z).
Definition WA : Z := 2 ^ Z.of_nat (2 * S p + 3).
Definition WB : Z := 2 ^ Z.of_nat (2 * p + 3).
Definition stA (cA cB a b : Z) : Z := 4 * a + ((WB - cB - 3 * b) - WA) + cA.
Definition stB (cA cB b a' : Z) : Z := 4 * b + ((WA - cA - 3 * a') - WB) + cB.
(* The constants are shared by all rounds, so that the numbers of level 2 are cheap to compute. *)
Definition zAB : nat -> Z * Z :=
  let cA := cAC (S p) in let cB := cAC p in
  fix go i := match i with
  | O => (gA0 - UoutC (S p), gB0 - UoutC p)
  | S i' => let '(a, b) := go i' in let a' := stA cA cB a b in (a', stB cA cB b a')
  end.
Definition zA (i : nat) : Z := fst (zAB i).
Definition zB (i : nat) : Z := snd (zAB i).
Lemma zAB_S i : zA (S i) = stA (cAC (S p)) (cAC p) (zA i) (zB i) /\ zB (S i) = stB (cAC (S p)) (cAC p) (zB i) (zA (S i)).
Proof.
  unfold zA, zB. change (zAB (S i)) with (let '(a, b) := zAB i in let a' := stA (cAC (S p)) (cAC p) a b in (a', stB (cAC (S p)) (cAC p) b a')).
  destruct (zAB i) as [a b]. split; reflexivity.
Qed.
Definition xqN (i : nat) : N := xs (x0Kap kap) (DKap kap) (S i).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
(* What the i-th round of the two walks needs: both offsets are far enough below zero and even, and every gap is wide enough. *)
Definition affOK (i : nat) : Prop :=
  (3 * (zA i + Z.of_nat (S p) + 4) + cAC (S p) <= 2 /\ Z.even (zA i) = true /\ 0 <= UoutC (S p) + zA i /\ 0 <= zA (S i) + UoutC (S p)) /\
  (3 * (zB i + Z.of_nat p + 4) + cAC p <= 2 /\ Z.even (zB i) = true /\ 0 <= UoutC p + zB i /\ 0 <= zB (S i) + UoutC p) /\
  1 <= WB - cAC p - 3 * zB i /\ 1 <= WA - cAC (S p) - 3 * zA (S i) /\ 1 <= WA - cAC (S p) - 3 * zA i.
Definition affineTo (k : nat) := forall i, (i < k)%nat -> affOK i.
Lemma z_eq m : affineTo m ->
  forall i, (i <= m)%nat -> eA p gAn gBn i = zA i /\ eB p gAn gBn i = zB i.
Proof.
  intros HAf. destruct (consts (S p) ltac:(lia)) as (EUA & ECA & _). destruct (consts p ltac:(lia)) as (EUB & ECB & _).
  induction i as [|i IH]; intro Hi.
  - unfold eA, eB, zA, zB. cbn [eAB zAB fst snd]. unfold eA0, eB0. rewrite EUA, EUB. lia.
  - destruct (IH ltac:(lia)) as [Ea Eb].
    destruct (HAf i ltac:(lia)) as (_ & _ & H3 & H4 & _).
    assert (EA' : eA p gAn gBn (S i) = zA (S i)).
    { rewrite eA_S. unfold HA, mB. rewrite stepm_eq, mmem_S; rewrite ?Ea, ?Eb, ?ECA, ?ECB; unfold muZ.
      - rewrite (proj1 (zAB_S i)). unfold stA, WA, WB. reflexivity.
      - exact H3. }
    split; [exact EA'|].
    rewrite eB_S. unfold HB, mA. rewrite stepm_eq, mmem_S; rewrite ?EA', ?Eb, ?ECA, ?ECB; unfold muZ.
    + rewrite (proj2 (zAB_S i)). unfold stB, WA, WB. reflexivity.
    + exact H4.
Qed.
(* The same affine prefix supplies the two walks and both initial heights. *)
Lemma affine_runs m : (0 < m)%nat -> affineTo m ->
  (forall i, (i < m)%nat -> mOK (S p) (eA p gAn gBn i) (HA p gAn gBn i)) /\
  (forall i, (i < m)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)) /\
  Z.of_nat (HA p gAn gBn 0) = WB - cAC p - 3 * zB 0.
Proof.
  intros Hm HAff. pose proof (z_eq m HAff) as HZ.
  destruct (consts (S p) ltac:(lia)) as (EUA & ECA & _). destruct (consts p ltac:(lia)) as (EUB & ECB & _).
  split.
  - intros i Hi. destruct (HZ i ltac:(lia)) as [E1 _]. destruct (HZ (S i) ltac:(lia)) as [E2 _].
    destruct (HAff i Hi) as [A _]. unfold mOK. rewrite <- eA_S, E1, E2, EUA. rewrite <- ECA, lin3d25_window.cA_Tthr in A. split; [lia|tauto].
  - split.
    + intros i Hi. destruct (HZ i ltac:(lia)) as [_ E1]. destruct (HZ (S i) ltac:(lia)) as [_ E2].
      destruct (HAff i Hi) as (_ & B & _). unfold mOK. rewrite <- eB_S, E1, E2, EUB. rewrite <- ECB, lin3d25_window.cA_Tthr in B. split; [lia|tauto].
    + destruct (HAff O Hm) as (_ & _ & A & _). destruct (HZ O ltac:(lia)) as [_ EB].
      unfold HA, mB. rewrite mmem_S; rewrite EB, ECB; [reflexivity | exact A].
Qed.
End Seq.
(* the gap that the k rounds leave in front of the next train *)
Definition GsF (p k : nat) (gA0 gB0 : Z) : N := Z.to_N (UoutC (S p) + zA p gA0 gB0 k).
End lin3e23_seq.

Module lin3e25_stop.
Import lin3d26_debris.
Lemma dstk_snoc' Ms : forall m, dstk (Ms ++ [m]) = [2; 3 + m] ++ dstk Ms.
Proof.
  induction Ms as [|a Ms IH]; intro m; [reflexivity|].
  cbn [app dstk]. rewrite IH. cbn [app]. reflexivity.
Qed.
End lin3e25_stop.

Module lin3e23_end.
Import lin3e82_word lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3d24_leftend lin3e15_psi lin3e22_fam
 lin3e22_stop lin3e23_body.
Theorem walk_A p KAc gA0 gB0 k Z : 1 <= p ->
  (forall i, i < k -> mOK (S p) (eA p gA0 gB0 i) (HA p gA0 gB0 i)) ->
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^gA0 *> trainR (map (HA p gA0 gB0) (seq 0 k)) Z) -[tm]->*
  cfgR (ls 0inf (dstk (map (mA p gA0 gB0) (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA p gA0 gB0 k)) *> Z).
Proof.
  intros Hp HA1.
  pose proof (walk_run (S p) ltac:(lia) (map (HA p gA0 gB0) (seq 0 k) ++ []) (eA p gA0 gB0 0) (ls 0inf (KAc ++ KA)) Z) as W.
  rewrite (wEnd_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []) in W.
  rewrite (wMs_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []) in W.
  cbn [Nat.add wEnd wMs] in W. rewrite !app_nil_r in W. rewrite <- gA0_eq, <- lin3w_wipe.ls_append in W.
  2: exact Hp.
  apply W. rewrite <- (app_nil_r (map _ _)).
  apply (wOK_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []).
  - intros i Hi. apply HA1. lia.
  - exact I.
Qed.
Local Open Scope Z_scope.
Local Close Scope Z_scope.
Definition Start (p : nat) (KAc : list nat) (G Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat G) *> train Long p (N.to_nat Fb) R).
Local Open Scope Z_scope.
Section StartZ.
Variables (p kap : nat).
Definition x0N : N := xs (x0Kap kap) (DKap kap) 0.
Definition G0Z : Z := Ew (wFresh (S p)) + 2 - Z.of_N (x0N + 2 * 4 ^ N.of_nat (S p)).
End StartZ.
End lin3e23_end.

Module lin3e25_body.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend
 lin3d38_level0 lin3b2_rle lin3m2_ahalf lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end.
Definition Fin (v : side) : Prop := exists X : list run, v = den X 0inf.
Lemma Fin_den X : Fin (den X 0inf).
Proof. exists X. reflexivity. Qed.
Lemma Fin_app (l : list Sym) v : Fin v -> Fin (l *> v).
Proof.
  intros [X ->]. induction l as [|a l [Y IH]]; [exists X; reflexivity|].
  exists ((a, 1%N) :: Y). cbn [den]. rewrite <- IH. reflexivity.
Qed.
Lemma Fin_pow n v : Fin v -> Fin ([S0]^^n *> v).
Proof. intros [X ->]. exists ((S0, N.of_nat n) :: X). cbn [den]. rewrite Nat2N.id. reflexivity. Qed.
Lemma Fin_trainR T : forall v, Fin v -> Fin (trainR T v).
Proof.
  induction T as [|h T IH]; intros v Hv; [exact Hv|].
  cbn [trainR]. apply Fin_app, Fin_pow, IH, Hv.
Qed.
Lemma Fin_train w q g v : Fin v -> Fin (train w q g v).
Proof. intro H. apply Fin_trainR, Fin_app, Fin_pow, H. Qed.
Lemma Fin_open w q g v : Fin v -> Fin (openTrain w q g v).
Proof. intro H. apply Fin_pow, Fin_train, H. Qed.
(* One pass of the counter over the stack K stops with the blocks Hs and a free gap f in front of X (StopAt).
   A row of h blanks that returns through K leads to the next stop (Turn). An overflow leaves such a row. *)
Section Pass.
Variables (M : nat) (Hs K : list nat) (G : N).
Definition StopAt (f : N) (X : side) : Q * tape :=
  cfgR (ls 0inf (K ++ KA)) 2 (enc (phiO M (lin3d44_partial.fresh M)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR Hs (Dd *> [S0]^^(N.to_nat f) *> X)).
Definition Turn (h : nat) (f : N) : Prop := forall X, Fin X -> Barr0 (retS K ([S0]^^h *> X)) -[tm]->* StopAt f X.
Hypothesis HK : Forall (le 2) K.
Variables (PE : nat) (a : Z) (g' : nat).
Lemma over f X : OffOvf M Hs PE G f a g' ->
  StopAt f X -[tm]->+ Barr0 (retS K ([S0]^^(Z.to_nat (a - 2)) *> WOv PE *> [S0]^^g' *> X)).
Proof using HK.
  intro HO. destruct (HO 0inf (K ++ KA) X) as (rho & nE & Ea & W).
  replace (3 + (3 * rho + nE)) with (Z.to_nat (a - 2)) in W by lia.
  exact (progress_trans _ _ _ _ W (back K _ _ HK)).
Qed.
(* Both table columns make the same two turns. The input t changes only the first one. *)
Theorem memo_prefix t f1 f2 (gap : nat) X : Turn (t - 2) f1 -> OffOvf M Hs PE G f1 a g' -> Turn (Z.to_nat (a - 2)) f2 -> Fin X ->
  Barr0 (retS ([2; t] ++ K) ([S0]^^gap *> X)) -[tm]->* StopAt f2 (WOv PE *> [S0]^^g' *> mk6 *> [S0]^^gap *> X).
Proof using HK.
  intros T1 HO T2 HX. assert (H1 : Fin (mk6 *> [S0]^^gap *> X)) by apply (Fin_app mk6), Fin_pow, HX.
  eapply evstep_trans; [exact (T1 _ H1)|].
  eapply evstep_trans; [exact (progress_evstep _ _ _ (over f1 _ HO))|].
  apply T2, Fin_app, Fin_pow, H1.
Qed.
End Pass.
Section BodyF.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation SA := (SA p KAc gA0 gB0).
Local Notation visK := (visK p KAc gA0 gB0).
Local Notation visG := (visG p gA0 gB0).
Local Notation eT := (eT p gA0 gB0).
Local Notation gd := (gd p).
Local Notation n3 := (n3 p gA0 gB0).
Local Notation FbN := (FbN p gA0 gB0).
Local Notation CycOK := (CycOK p gA0 gB0 NA).
(* The B column. The least row it reads is the one that a full cycle leaves on the A stack, and every further blank
   goes into the gap. *)
Definition MemoBf : Prop := forall n v, Fin v -> S (mA 0) <= n ->
  Barr0 (retS KAc ([S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p))) (tc t1 *> [S0]^^(gB0 + (n - S (mA 0))) *> v).
Definition MemoAf : Prop := forall n v, Fin v -> NA <= n ->
  Barr0 (retS KBc ([S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p)))) (tc t1 *> [S0]^^gA0 *> mk6 *> [S0]^^n *> v).
Lemma visK_S k : visK (S k) = [2; 3 + mA k] ++ visK k.
Proof. unfold lin3e23_body.visK. rewrite seq_S, map_app. cbn [Nat.add map]. rewrite lin3e25_stop.dstk_snoc'. reflexivity. Qed.
Lemma visK_ge2 k : Forall (le 2) (visK k).
Proof using HKA. apply Forall_app. split; [apply dstk_ge2|exact HKA]. Qed.
(* One round trip of the counter. A row of blanks returns through the A stack and is read over the B stack.
   However the register falls there, the row it leaves returns through the B stack and is read over the
   A stack. Both parities of level, every cycle and the two table columns use this trip. *)
Section Trip.
Hypothesis MA : MemoAf.
Hypothesis MB : MemoBf.
Variable k : nat.
Definition visKB : list nat := dstk (map mB (seq 0 k)) ++ KBc.
Lemma visKB_ge2 : Forall (le 2) visKB.
Proof using HKB. apply Forall_app. split; [apply dstk_ge2|exact HKB]. Qed.
Theorem trip_in h X : Fin X -> (forall i, i < k -> mOK p (eB i) (HB i)) -> (k = O -> S (mA O) <= h) -> (0 <= Uout p + eT k h)%Z ->
  Barr0 (retS (visK k) ([S0]^^h *> X)) -[tm]->*
  cfgR (ls 0inf (visKB ++ KA)) 2 (enc (phiO p (2 * Lp p - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout p + eT k h)) *> X).
Proof using Hp MB.
  intros HX HB H0 HU. unfold visKB, lin3e23_body.visK. destruct k as [|j].
  - specialize (H0 eq_refl). replace (Z.to_nat (Uout p + eT 0 h)) with (gB0 + (h - S (mA 0))); [exact (MB h X HX H0)|].
    unfold lin3e23_body.eT in *. change (eB 0) with (eB0 p gB0) in *. unfold eB0 in *. lia.
  - rewrite eT_S in *. change (seq 0 (S j)) with (O :: seq 1 j) at 1. cbn [map].
    rewrite ret_dstk, (seq_map_shift mA j), map_map.
    assert (B : mOK p (eB j) h) by (destruct (HB j ltac:(lia)) as (B1 & B2 & B3 & _); unfold mOK; repeat split; try assumption; lia).
    pose proof (walk_seq p Hp eB (lin3e23_body.HB p gA0 gB0) (eB_S p gA0 gB0) j h (ls 0inf (KBc ++ KA)) X ltac:(intros i Hi; apply HB; lia) B) as W.
    rewrite <- (gB0_eq p Hp gA0 gB0), <- lin3w_wipe.ls_append, app_assoc in W.
    eapply evstep_trans; [|exact W]. change (fun i => S (mA (S i))) with (lin3e23_body.HB p gA0 gB0).
    destruct (map (lin3e23_body.HB p gA0 gB0) (seq 0 j) ++ [h]) as [|h0 T] eqn:EL; [destruct (map _ (seq 0 j)); discriminate|].
    pose proof (MB _ _ (Fin_trainR (h0 :: T) X HX) (le_n _)) as M. rewrite Nat.sub_diag, Nat.add_0_r in M. exact M.
Qed.
Theorem trip_out Y : Fin Y -> (forall i, i < k -> mOK (S p) (eA i) (HA i)) -> NA <= hd gd (map HA (seq 0 k)) ->
  Barr0 (retS visKB ([S0]^^gd *> Y)) -[tm]->*
  cfgR (ls 0inf (visK k ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p)))) (tc t1 *> [S0]^^(N.to_nat (visG k)) *> trainR [gd] Y).
Proof using Hp MA.
  intros HY HA HN. unfold lin3e23_body.visK, lin3e23_body.visG. rewrite Z_N_nat, <- app_assoc.
  eapply evstep_trans; [|exact (walk_A p KAc gA0 gB0 k (trainR [gd] Y) Hp HA)]. rewrite <- lin3d31_child.trainR_app.
  unfold visKB. change HA with (fun i => S (mB i)) in *. rewrite <- (map_map mB S) in *. destruct (map mB (seq 0 k)) as [|m ms].
  - exact (MA gd Y HY HN).
  - rewrite ret_dstk. exact (MA (S m) _ (Fin_trainR _ _ HY) HN).
Qed.
(* THE TURN OF THE COUNTER. A row in front of the stack of visit k turns to visit k, for the first visit as for every other. *)
Theorem visit_turn h : (forall i, i < k -> mOK (S p) (eA i) (HA i)) -> (forall i, i < k -> mOK p (eB i) (HB i)) -> (k = O -> S (mA O) <= h) ->
  (Kd p <= eT k h)%Z -> NA <= hd gd (map HA (seq 0 k)) ->
  Turn (S p) (dts (S p)) (visK k) (visG k) h (Z.to_N (eT k h - Kd p)).
Proof using Hp HKB MA MB.
  intros HAa HBa H0 HK HN X HX. pose proof (Kd_nonneg p) as K0.
  assert (U0 : (0 <= Uout p)%Z) by (apply lin3d25_comp.Uout_nonneg).
  assert (HU : (0 <= Uout p + eT k h)%Z) by lia.
  unfold StopAt. rewrite Z_N_nat.
  eapply evstep_trans; [exact (trip_in h X HX HBa H0 HU)|].
  eapply evstep_trans; [apply progress_evstep, (fall p visKB _ (eT k h) X visKB_ge2); [lia|exact HK]|].
  exact (trip_out _ (Fin_trainR _ _ (Fin_app _ _ (Fin_pow _ _ HX))) HAa HN).
Qed.
End Trip.
(* The first half of a cycle: the register takes its first marker and overflows. The marker leaves a mark on the stack, and the
   row stands in front of it. *)
Theorem cycle_row k x Fb R : CycOK k x Fb ->
  SA k Fb R -[tm]->+ Barr0 (retS (visK (S k)) ([S0]^^(n3 k x) *> WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R)).
Proof using Hp HKA.
  intros [_ (A1 & A2 & A3 & A4) HF _ _ _]. unfold lin3e23_body.SA, lin3e23_body.visG. rewrite Z_N_nat.
  eapply progress_trans; [exact (one_marker.comp1 (S p) _ (eA k) gd _ ltac:(lia) A1 A2 A3 A4)|].
  fold (mA k). rewrite <- lin3w_wipe.ls_append, app_assoc, <- visK_S, <- (Z_N_nat (Uout (S p) + _)).
  exact (over (S p) (dts p) (visK (S k)) _ (visK_ge2 _) _ _ _ Fb R HF).
Qed.
Theorem cycle_runF k x Fb R : Fin R -> MemoAf -> MemoBf -> CycOK k x Fb ->
  SA k Fb R -[tm]->+ SA (S k) (FbN k x) (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
Proof using Hp HKA HKB.
  intros HR MA MB C. eapply progress_evstep_trans; [exact (cycle_row k x Fb R C)|]. destruct C as [HAa _ _ HBa HKd HNA].
  exact (visit_turn MA MB (S k) _ HAa HBa ltac:(discriminate) HKd HNA _ (Fin_app _ _ (Fin_pow _ _ HR))).
Qed.
End BodyF.
Local Open Scope Z_scope.
Section SeqF.
Variables (p : nat) (gA0 gB0 : Z).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Lemma mA0_eq : 1 <= WA p - cAC (S p) - 3 * zA p gA0 gB0 0 ->
  Z.of_nat (S (mA p gAn gBn 0)) = WA p - cAC (S p) - 3 * zA p gA0 gB0 0.
Proof.
  intro H. destruct (consts (S p) ltac:(lia)) as (_ & ECA & _).
  destruct (z_eq p gA0 gB0 Hp HgA HgB O (fun i (Hi : (i < 0)%nat) => ltac:(lia)) O (le_n O)) as [E0 _].
  pose proof (mmem_S (S p) (eA p (Z.to_nat gA0) (Z.to_nat gB0) 0)) as M. rewrite E0, ECA in M. unfold muZ in M.
  fold (WA p) in M. specialize (M H). rewrite <- E0 in M at 1. exact M.
Qed.
End SeqF.
Local Close Scope Z_scope.
End lin3e25_body.

Module lin3e55_reent.
Import lin3e82_word lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d28_climb lin3d44_partial lin3m2_reent lin3s2_train
 lin3m3_reent lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_comp lin3d18_frame lin3d32_rho lin3d32_climb lin3e15_psi one_fall.
Local Open Scope Z_scope.
(* A fresh register at an even offset takes the marker in front of a wide gap, whatever its word is. *)
Lemma climb_even P e H0 : (2 <= P)%nat -> 0 <= Uout P + e -> Z.even e = true -> cstep P e H0 <= - Tthr (S P) -> (20 * S P + 10 <= H0)%nat ->
  let G0 := Z.to_nat (Uout P + e) in exists s2 k, let G1 := Z.to_nat (UO (S P) t1 s2 + cstep P e H0) in
  (s2 <= 2 * Lp (S P))%nat /\ 0 <= UO (S P) t1 s2 + cstep P e H0 /\
  (k + rl (enc (phiO (S P) s2)) + G1 = rl (enc (phiO P (fresh P))) + G0 + 6 + H0)%nat /\
  forall l n r, cfgR l n (enc (phiO P (fresh P))) (tc t1 *> [S0]^^G0 *> mk6 *> [S0]^^H0 *> r) -[tm]->*
    cfgR l (k + n) (enc (phiO (S P) s2)) (tc t1 *> [S0]^^G1 *> r).
Proof.
  intros P2 HU Even C HH G0. destruct (fresh_word P ltac:(lia)) as (EX & Ok & _ & Len & _).
  pose proof (UO_reg P _ true _ ltac:(lia) Ok Len EX) as U. fold (Uout P) in U.
  assert (B : beta P = c1 (S P) - 4 * c1 P + 4) by (apply beta_c1; lia).
  assert (S3 : c1 (S P) <= 5 * Z.of_nat (S P) + 4).
  { rewrite c1_formula by lia. unfold SW. pose proof (dsum_dg (blk (S P) (Lp (S P) - 1))) as D. pose proof (lin3s9_fresh.cellsW_le (blk (S P) (Lp (S P) - 1))) as W.
    rewrite blk_len in W. lia. }
  assert (T1 : 0 <= Tthr (S P)) by (unfold Tthr, lin3d14_kappa.e; lia). unfold cstep in *. rewrite B in *.
  destruct (UO_mod4 P t1 (fresh P) (or_intror eq_refl) ltac:(unfold fresh; lia)) as [q Hq]. apply Z.even_spec in Even as [j Hj].
  assert (E0 : Z.of_nat G0 = 4 * Z.of_nat q + 2 * j) by (unfold G0; rewrite <- Hj, <- Hq; unfold Uout, fresh in *; lia). clearbody G0.
  assert (exists m g, G0 = (4 * m + g)%nat /\ (g = 0 \/ g = 2)%nat) as (m & g & Eg & Gg).
  { exists (G0 / 4)%nat, (G0 mod 4)%nat. pose proof (Nat.div_mod_eq G0 4). pose proof (Nat.mod_upper_bound G0 4 ltac:(lia)). lia. }
  assert (EG0 : Z.of_nat G0 = UO P t1 (fresh P) + e) by lia. unfold Uout in U. fold (fresh P) in U.
  destruct (settle t1 g P true (wFresh P) m (N.of_nat H0) (or_intror eq_refl) ltac:(lia) ltac:(lia) Len) as (hb & w & G' & d & (K' & L' & G6 & V') & Run); [lia|lia|].
  destruct (reg_index (S P) hb w K' L') as (i & A & F & _). rewrite LpN_eq in A.
  pose proof (UO_reg (S P) _ hb w ltac:(lia) K' L' F) as U'. set (s2 := N.to_nat i) in *.
  exists s2, d. cbv zeta. replace (Z.to_nat (UO (S P) t1 s2 + (4 * e + Z.of_nat H0 - (c1 (S P) - 4 * c1 P + 4)))) with (N.to_nat G') by lia.
  assert (R : forall l n r, cfgR l n (enc (phiO P (fresh P))) (tc t1 *> [S0]^^G0 *> mk6 *> [S0]^^H0 *> r) -[tm]->*
    cfgR l (d + n) (enc (phiO (S P) s2)) (tc t1 *> [S0]^^(N.to_nat G') *> r)).
  { intros l n r. unfold fresh. rewrite EX, F, Eg. pose proof (Run n l r) as Q. rewrite Nat2N.id in Q. exact Q. }
  split; [unfold s2; lia|]. split; [lia|]. split; [|exact R].
  pose proof (lin3b1_jump.conserve_R 0 _ (tc t1 ++ [S0]^^G0 ++ mk6 ++ [S0]^^H0) (d + 0) _ (tc t1 ++ [S0]^^(N.to_nat G'))
    ltac:(intros l r; rewrite !Str_app_assoc; exact (R l 0%nat r))) as Q.
  rewrite !length_app, !lpow_length in Q. cbn [length mk6] in Q. lia.
Qed.
Local Open Scope nat_scope.
Theorem reent_step_x P (e : Z) H0 H1 l0 r : (0 <= Uout P + e)%Z ->
  2 <= P -> Z.even e = true -> 20 * S P + 10 <= H0 -> TrainOK (S P) (cstep P e H0) H1 ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR [H0; H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e H0]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + stepm (S P) (cstep P e H0) H1)) *> r).
Proof.
  intros HU HP Hev HH HT. destruct HT as (Hc1 & Hev1 & Hh1).
  destruct (climb_even P e H0 HP HU Hev ltac:(lia) HH) as (s2 & k & Hs2 & U2 & Wk & Hrun). set (e1 := cstep P e H0) in *.
  set (h := Z.to_nat (stepm (S P) e1 H1 + Uout (S P))).
  assert (Hhz : Z.of_nat h = (stepm (S P) e1 H1 + Uout (S P))%Z) by (unfold h; lia).
  destruct (even_marker (S P) s2 (k + 2) e1 l0 (Z.to_nat (UO (S P) t1 s2 + e1)) H1 r ltac:(lia) Hs2 Hc1 Hev1 ltac:(lia) Hh1) as (m & Hm & Hrun2). fold h in Hrun2.
  assert (Em : m = mRe P e H0).
  { unfold mRe, mReZ. unfold Vreg in Hm. rewrite cellsFO in Hm. fold e1.
    assert (E1 : (e1 = 4 * e + Z.of_nat H0 - beta P)%Z) by reflexivity.
    lia. }
  subst m.
  cbn [trainR]. eapply evstep_progress_trans; [exact (Hrun l0 2 _)|]. cbn [trainR] in Hrun2.
  replace (Z.to_nat (Uout (S P) + stepm (S P) e1 H1)) with h by (unfold h; f_equal; lia).
  unfold fresh. exact Hrun2.
Qed.
Theorem reent_run P G H0 H1 e st l0 r : (2 <= P)%nat -> Reent P G H0 H1 e st ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(N.to_nat G) *> trainR [N.to_nat H0; N.to_nat H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e (N.to_nat H0)]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + st)) *> r).
Proof.
  intros HP (Ee & He & HH & Hc & Hev & Est & Hh). pose proof (Nat.lt_le_incl _ _ HP) as P1.
  rewrite pw2_eq in *.
  assert (Es : st = stepm (S P) (cstep P e (N.to_nat H0)) (N.to_nat H1)).
  { rewrite Est, stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  clear Est. subst st.
  pose proof (reent_step_x P e (N.to_nat H0) (N.to_nat H1) l0 r ltac:(lia) HP He ltac:(lia) (conj Hc (conj Hev Hh))) as R.
  replace (N.to_nat G) with (Z.to_nat (Uout P + e)) by lia.
  exact R.
Qed.
End lin3e55_reent.

Module lin3e55_even.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d24_leftend lin3m2_ahalf lin3m2_reent
 lin3m3_reent lin3m3_beven lin3e23_body lin3e25_body lin3e55_reent lin3e22_fam lin3d38_level0.
Lemma LpN_nat6 q : N.to_nat (6 * LpN q) = 6 * Lp q.
Proof. rewrite LpN_eq. lia. Qed.
Lemma N_Z G : N.to_nat G = Z.to_nat (Z.of_N G).
Proof. lia. Qed.
Section Even.
Variable p : nat.
Hypothesis Hp : 3 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation visK := (visK p KAc gA0 gB0).
Local Notation visG := (visG p gA0 gB0).
Variable k : nat.
Hypothesis Hk : 1 <= k.
Variables (GB : N) (e e2 st2 : Z).
Let mR : nat := mRe (S p) e (6 * Lp p).
Hypothesis HAff : forall i, i < k -> mOK (S p) (eA i) (HA i).
Hypothesis HBa : forall i, i < k -> mOK p (eB i) (HB i).
Hypothesis HGB : Z.of_N GB = (Uout p + eT p gA0 gB0 k (S mR))%Z.
Hypothesis HNA : NA <= HA 0.
Hypothesis HR2 : Reent (S p) (visG k) (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) e st2.
(* The stack of visit k with the mark that the reentry leaves on it. *)
Definition KE : list nat := [2; 3 + mR] ++ visK k.
Lemma KE_ls : ls 0inf (KE ++ KA) = ls (ls 0inf (visK k ++ KA)) [2; 3 + mR].
Proof. unfold KE. rewrite <- app_assoc. apply lin3w_wipe.ls_append. Qed.
Lemma KE_ge2 : Forall (le 2) KE.
Proof using HKA. repeat apply Forall_cons; [apply le_n|clear; lia|exact (visK_ge2 p KAc gA0 gB0 HKA k)]. Qed.
(* On an even level the register falls at a mark one size below, and the way back reenters one size above. *)
Theorem turn_even h st3 : Beven p GB (N.of_nat h) e2 st3 ->
  Turn (S (S p)) (dts p) KE (Z.to_N (Uout (S (S p)) + st2)) h (Z.to_N (st3 - Kd (p - 1))).
Proof using Hp HKB MA MB Hk HAff HBa HGB HNA HR2.
  intros BE X HX. unfold StopAt. rewrite KE_ls, !Z_N_nat.
  set (Y := train Long p (Z.to_nat (st3 - Kd (p - 1))) X).
  set (hM := S (lin3s2_train.mmem (p - 1) e2)) in *.
  assert (HY : Fin Y) by apply Fin_train, HX.
  unfold KE. rewrite (ret_dstk (visK k) mR [] h X : retS ([2; 3 + mR] ++ visK k) _ = _).
  eapply evstep_trans; [exact (trip_in p ltac:(lia) KAc KBc gA0 gB0 MB k (S mR) (trainR [h] X) (Fin_trainR [h] _ HX) HBa ltac:(lia) ltac:(rewrite <- HGB; lia))|].
  rewrite <- HGB, <- N_Z, <- (Nat2N.id h).
  eapply evstep_trans; [exact (progress_evstep _ _ _ (fall_even p (visKB p KBc gA0 gB0 k) _ _ _ _ X BE (visKB_ge2 p KBc gA0 gB0 HKB k)))|].
  eapply evstep_trans; [apply (trip_out p ltac:(lia) KAc KBc gA0 gB0 NA MA k (trainR [hM] Y) (Fin_trainR [hM] _ HY) HAff); destruct k; [lia|exact HNA]|].
  pose proof (reent_run (S p) (visG k) (6 * LpN p) (N.of_nat hM) e st2 (ls 0inf (visK k ++ KA)) Y ltac:(lia) HR2) as W.
  rewrite LpN_nat6, Nat2N.id in W. exact (progress_evstep _ _ _ W).
Qed.
(* The register takes one marker and leaves two tokens. The next register overflows, and its row stands in front of the longer list. *)
Theorem even_row Fb R st1 a1 g1 : Reent (S p) (visG k) (6 * LpN p) (6 * LpN (p - 1)) e st1 ->
  OffOvf (S (S p)) (dts (p - 1)) (2 * p + 4) (Z.to_N (Uout (S (S p)) + st1)) Fb a1 g1 ->
  SA p KAc gA0 gB0 k Fb R -[tm]->+
  Barr0 (retS KE ([S0]^^(Z.to_nat (a1 - 2)) *> WOv (2 * p + 4) *> [S0]^^g1 *> R)).
Proof using Hp HKA.
  intros HR1 HO. unfold SA, train at 1. assert (E2 : dts (S p) = 6 * Lp p :: 6 * Lp (p - 1) :: dts (p - 1)).
  { clear - Hp. destruct p as [|q]; [lia|]. replace (S q - 1) with q by lia. reflexivity. }
  rewrite E2.
  pose proof (reent_run (S p) (visG k) (6 * LpN p) (6 * LpN (p - 1)) e st1 (ls 0inf (visK k ++ KA)) (train Long (p - 1) (N.to_nat Fb) R) ltac:(clear - Hp; lia) HR1)
    as W. rewrite !LpN_nat6 in W.
  eapply progress_trans; [exact W|]. fold mR. rewrite <- KE_ls, <- (Z_N_nat (Uout (S (S p)) + st1)).
  exact (over _ _ KE _ KE_ge2 _ _ _ Fb R HO).
Qed.
End Even.
End lin3e55_even.

Module lin3e57_ev.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd
 lin3d24_leftend lin3d38_level0 lin3m1_shed lin3e24_coord lin3e12_place lin3e23_body.
Theorem child_die p s (y : Z) G K1 n R : 1 <= p -> s <= 2 * Lp (S p) -> Forall (le 2) K1 ->
  Z.of_nat G = (UO (S p) t1 s + y)%Z -> (0 <= Uout p + y - Kturn p)%Z -> (Kd p <= y - Kturn p)%Z ->
  cfgR (ls 0inf (K1 ++ KA)) n (enc (phiO (S p) s)) (tc t1 *> [S0]^^G *> R) -[tm]->+
  Barr0 (retS K1 ([S0]^^(S (mS s n)) *> train Long (S p) (Z.to_nat (y - Kturn p - Kd p)) R)).
Proof.
  intros Hp Hs HK HG Hh HKd.
  assert (Hn : (N.of_nat s <= 2 * LpN (S p))%N) by (rewrite LpN_eq; lia).
  pose proof (bOf_UO p (N.of_nat s) Hp Hn) as E. rewrite Nat2N.id in E.
  pose proof (level_run p t1 (N.of_nat s) (N.of_nat G) (ls 0inf (K1 ++ KA)) n R Hp (or_intror eq_refl) Hn ltac:(lia)) as W. rewrite !Nat2N.id in W.
  eapply evstep_progress_trans; [exact W|].
  apply (fall p ([2; 3 + mS s n] ++ K1) _ (y - Kturn p)%Z R); [|lia|exact HKd].
  repeat apply Forall_cons; [lia|lia|exact HK].
Qed.
End lin3e57_ev.
