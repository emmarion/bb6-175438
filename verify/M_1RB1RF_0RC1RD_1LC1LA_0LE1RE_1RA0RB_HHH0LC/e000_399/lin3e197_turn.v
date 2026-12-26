From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_entry.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e15_psi lin3e136_ev lin3c3_marker lin3t_lang lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition W1 p := blk p (Lp p - 1).
Lemma high p : 1 <= p -> length (W1 p) = p /\
  phiO p (Lp p) = (2 :: [1]) ++ dg (W1 p) ++ [0] /\
  (Ew (W1 p) + Z.of_N (cellsW (W1 p)) = p4 (S p) - 2 * Z.of_nat p - 4)%Z.
Proof.
  intro Hp. pose proof (Lp_pos p). unfold W1.
  assert (HN : (N.of_nat (Lp p - 1) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 1))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  split; [apply blk_len|]. split.
  - unfold phiO. rewrite Nat.leb_refl. destruct (Lp p =? 0) eqn:D; [apply Nat.eqb_eq in D; lia|reflexivity].
  - destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E.
    rewrite Ew_Ev, blk_len in E. rewrite <- blkN_eq in E at 1. rewrite idx_blkN in E by exact HN.
    rewrite p4_Lp. lia.
Qed.
Definition upcost p := usedF (FO p tE) (2*Lp p-2) (Lp p-2).
Definition launch p l G r := cfgR l 2 (enc (phiO p (2*Lp p-2))) ([S0]^^G *> r).
Definition surplus p G :=
  (2*p4 (S p) - 2*Z.of_nat p - 10 - Z.of_N (cellsW (W0 p)) - Z.of_nat G)%Z.
Lemma lift_cost p : 1<=p ->
  (Z.of_nat (upcost p) = 3*Z.of_nat (Lp p) - 5
    + Z.of_N (cellsW (W1 p)) - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro P. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  destruct (W0_facts p P) as (_ & L & _ & X & _).
  destruct (high p P) as (M & Y & _).
  pose proof (usedF_eq (FO p tE) (2*Lp p-2) (Lp p-2) (or_introl eq_refl)
    ltac:(cbn [maxS]; lia) ltac:(lia)) as U. fold (upcost p) in U.
  replace (2*Lp p-2-(Lp p-2)) with (Lp p) in U by lia.
  unfold cellsF, encF in U. cbn [phiF fst snd] in U. rewrite X,Y in U.
  change (enc ((2 :: [0]) ++ dg (W0 p) ++ [0])) with (regP [0] (W0 p)) in U.
  change (enc ((2 :: [1]) ++ dg (W1 p) ++ [0])) with (regP [1] (W1 p)) in U.
  rewrite !rl_regP, L,M in U by reflexivity. cbn [hc] in U. lia.
Qed.
Lemma cross p G : 1<=p -> 4*Lp p <= G ->
  Rep (KE,[1],p,(surplus p G - p4 (S p))%Z) (W1 p) (N.of_nat (G-upcost p)) /\
  forall l r, launch p l G r -[tm]->+
   cfgK KE [1] (W1 p) l (3*(Lp p-2)+2) ([S0]^^(G-upcost p) *> r).
Proof.
  intros P B. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia)
    (Lp p-2) ltac:(lia)) as T. fold (upcost p) in T.
  destruct (high p P) as (L & Y & E).
  split.
  - split; [intro J; rewrite J in L; cbn in L; lia|]. split; [exact L|]. split; [reflexivity|].
    unfold Eh. rewrite L, <- p4_eq. cbn [hv]. unfold surplus.
    pose proof (lift_cost p P). rewrite p4_Lp in *. lia.
  - intros l r.
    destruct (phi_jump (FO p tE) (2*Lp p-2) (Lp p-2) (G-upcost p) l 2 r
      (or_introl eq_refl) ltac:(cbn [maxS]; lia) ltac:(lia)) as (t & H & R).
    fold (upcost p) in R.
    replace (upcost p+(G-upcost p)) with G in R by lia.
    replace (2*Lp p-2-(Lp p-2)) with (Lp p) in R by lia.
    cbn [phiF fst snd] in R. rewrite Y in R.
    destruct t; [lia|eapply multistep_progress; exact R].
Qed.
Definition gap1 p := 6 * Lp (p-1).
Definition shrink p G := Z.to_nat
  (Z.of_nat (gap1 p) - 4*surplus p G - 4 - bk (S p) 1).
Lemma base_scale p : p4 (S (S p)) = (4 * p4 (S p))%Z.
Proof. rewrite !p4_eq, p4S. reflexivity. Qed.
Lemma small_bk p : 1<=p -> (bk (S p) 1 + Ew (W0 p) = p4 (S p))%Z.
Proof.
  intro P. destruct (W0_facts p P) as (_ & _ & _ & _ & _ & E).
  unfold bk,offh. replace (S p - 1) with p by lia. cbn [Nat.eqb]. lia.
Qed.
Definition permit p G :=
  2<=p /\ 4*Lp p <= G /\
  (16*Z.of_nat p + 24 <= surplus p G /\
   4*surplus p G + 4 + bk (S p) 1 <= Z.of_nat (gap1 p))%Z.
Theorem one_descent p G : permit p G -> forall l r, exists X,
  launch p l G (mk6 *> [S0]^^(gap1 p) *> r) -[tm]->+
  launch p (ls l [2;X]) (shrink p G) r /\
  X + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Proof.
  intros (P & B & L & U) l r.
  destruct (cross p G ltac:(lia) B) as (HR & R).
  set (a := 16*p+24). set (b := gap1 p - a).
  assert (H : 12*S p <= b /\ a + b = gap1 p).
  { unfold b,a. pose proof (small_bk p ltac:(lia)) as K.
    destruct (W0_facts p ltac:(lia)) as (_&_&_&_&_&E). lia. }
  set (I := (surplus p G - p4 (S p))%Z).
  set (F := (4*I+4-Z.of_nat a)%Z).
  set (s := (KE,[1],p,I)).
  assert (M : vmk s (N.of_nat a) = Some (KE,[1],S p,F)).
  { unfold vmk,s. cbv zeta. unfold F. rewrite nat_N_Z.
    assert (J : (16*Z.of_nat p+24 <= lval [1%nat] p I)%Z).
    { unfold lval,I. cbn [hv]. lia. }
    destruct (bres I) as [|[|[|[|j]]]]; repeat rewrite Z.leb_le;
      repeat match goal with |- context [Z.leb ?x ?y] =>
        rewrite (proj2 (Z.leb_le x y) ltac:(unfold a; lia)) end; reflexivity. }
  pose proof (StepOKC_mk _ _ _ M) as Y. rewrite Nat2N.id in Y.
  pose proof (base_scale p) as Sc.
  destruct (backoff_after s _ _ (S p) F b ltac:(lia) (proj1 H) KE 1 ltac:(discriminate) Y
    ltac:(unfold F,I; lia) ltac:(unfold F,I; lia)
    _ _ HR l (3*(Lp p-2)+2) r) as (X & T & _ & C).
  assert (E : gback (S p) F b 1 = shrink p G).
  { unfold gback,shrink,F,I. f_equal. lia. }
  rewrite Nat2N.id, E in T,C.
  replace (S p-1) with p in T,C by lia.
  exists X. split; [|unfold s in C; cbn [clS] in C; lia].
  eapply progress_evstep_trans; [apply R|].
  unfold launch. rewrite (proj1 (proj2 (proj2 (proj2 (W0_facts p ltac:(lia)))))).
  rewrite <- (proj2 H), (zeros_split a b). exact T.
Qed.
