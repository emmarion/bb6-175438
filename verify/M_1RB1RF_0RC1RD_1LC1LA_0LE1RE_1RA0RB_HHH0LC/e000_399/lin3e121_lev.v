From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e17_law lin3e109_num lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e23_end lin3e51_wakef lin3e84_seq lin3e72_join lin3e70_step lin3e96_ind lin3e109_alt lin3e112_eb lin3e112_cls lin3e112_join lin3e106_ev.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem lam_mod4 m Fb1 : Nat.even m = false -> LamL m Fb1 mod 4 = 0.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  pose proof (FbStop_real m Fb1 Em) as HF.
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He HR HF) as (_ & G1 & G2 & _). cbv zeta in G1, G2.
  assert (Egb : Z.of_nat (Z.to_nat (gE m) - N.to_nat (bneed (P0K (S m + 2)))) = gE m - Z.of_N (bneed (P0K (S m + 2)))) by lia.
  assert (HgB : (N.to_nat (bneed (P0K (S m + 2))) <= Z.to_nat (gE m))%nat) by lia.
  assert (Hg4 : ((Z.to_nat (gE m) - N.to_nat (bneed (P0K (S m + 2)))) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  pose proof (g_mod4 (S m) (seqL m) Hm He HR (FbStop m Fb1) HF _ HgB Hg4) as Hg1.
  exact (lamE_mod4 (S m) (seqL m) Hm He HR (FbStop m Fb1) HF _ (IE m Fb1) Hg1).
Qed.
Lemma tA_pos m (Fb1 : N) : Nat.even m = false -> 0 <= tAzE (seqL m).
Proof.
  intro Em. destruct (eb_seq m Fb1 Em) as (_ & Q2 & Q3 & _ & _ & Hg & _ & _). cbv zeta in Q2, Q3.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  pose proof (FbStop_real m Fb1 Em) as HF.
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He HR HF) as (_ & _ & _ & _ & _ & G5 & _). cbv zeta in G5.
  pose proof (ClE_pos (S m) (seqL m) Hm He HR (FbStop m Fb1) HF) as CP.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (2 * lp (seqL m) + 4 + 2)) as PL. unfold lin3e16_child.FF in Q2.
  rewrite EaS in Q3.
  set (w := 4 ^ Z.of_nat (2 * lp (seqL m) + 4 + 2)) in *. set (g := gE m) in *. set (h := hE m) in *.
  set (cl := ClE (S m) (seqL m)) in *. set (a := aL (S m)) in *. set (tA := tAzE (seqL m)) in *.
  clearbody w g h cl a tA. lia.
Qed.
Theorem eb_gapL m Fb1 : Nat.even m = false ->
  cFS m + 4100 <= aEB m Fb1 /\ (aEB m Fb1 - cFS m - 4) mod 4 = 1 /\ 0 <= aEB m Fb1.
Proof.
  intros Em. set (p' := lp (seqL (S m))). pose proof (tA_pos m Fb1 Em) as TP.
  destruct (eb_seq m Fb1 Em) as (_ & _ & _ & L1 & L2 & _ & _ & _). cbv zeta in L1, L2.
  pose proof (lam_mod4 m Fb1 Em) as LM.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (Ep' : p' = (qE m - 1)%nat) by (unfold p'; rewrite lp_S; lia).
  assert (Eq : Z.of_nat (qE m) = 184 * aL (S m) + 59) by lia.
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL.
  replace (S p') with (qE m) in EL by lia.
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (qE m - 10)) as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 1048576 * 4 ^ Z.of_nat (qE m - 10)).
  { replace (Z.of_nat (qE m)) with (10 + Z.of_nat (qE m - 10)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  destruct (aEB_closed m Fb1 Em) as [Ea _]. rewrite Ea.
  unfold cFS. rewrite (tAS_oddm m Em). fold p'. rewrite EaS.
  set (w := 4 ^ Z.of_nat (qE m)) in *. set (w0 := 4 ^ Z.of_nat (qE m - 10)) in *.
  set (Lam := LamL m Fb1) in *. set (tA := tAzE (seqL m)) in *.
  set (a := aL (S m)) in *. set (Ln := LN_ p') in *.
  clearbody Lam tA a Ln w0.
  split; [lia|]. split; [clear L1 L2 E4 PL EL; clearbody w; lia|]. lia.
Qed.
Theorem eb_far m Fb1 : Nat.even m = false ->
  let p' := lp (seqL (S m)) in let Fb := Fb0of m (aEBN m Fb1) in
  (4100 <= Fb)%N /\ ((Fb - 4) mod 4 = 1)%N /\ cFS m <= Z.of_N (aEBN m Fb1) /\
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p' Fb. destruct (eb_gapL m Fb1 Em) as (G1 & G2 & G3). destruct (eb_class m Fb1 Em) as (_ & _ & C3). cbv zeta in C3. fold p' in C3.
  set (aa := aEB m Fb1) in *. set (cf := cFS m) in *.
  assert (EFb : Z.of_N Fb = aa - cf).
  { unfold Fb. rewrite Fb0of_eq. fold cf. lia. }
  assert (EF : Z.of_N (Fb - 4) = aa - cf - 4) by lia.
  split; [lia|]. split; [|split; [lia|rewrite EF; exact C3]].
  apply N2Z.inj. rewrite N2Z.inj_mod, EF. change (Z.of_N 4) with 4. rewrite G2. reflexivity.
Qed.
