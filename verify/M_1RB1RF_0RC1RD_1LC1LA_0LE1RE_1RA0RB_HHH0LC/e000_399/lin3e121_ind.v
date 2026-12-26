From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e61_bnd.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d38_level0 lin3e17_val lin3e22_chk lin3e23_body.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e74_run lin3e23_end lin3e84_seq lin3e91_sweep lin3e72_join lin3e96_ind lin3e91_chain lin3e112_cls lin3e112_join lin3e91_irr lin3e121_c0 lin3e121_irr lin3e121_lev.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation costS n a q := (c0cost (lp (seqL (S n))) q (lin3e23_end.x0N (S (S n) + 2)) (Fb0of n a)).
Notation PbS n q := (2 * lp (seqL (S n)) + 5 + q)%nat.
Definition IrrL (n : nat) (a : N) (f : far) : Prop :=
  match f with
  | FarE P q g =>
      cFS n <= Z.of_N a /\ (4 <= q)%nat /\
      Z.of_N (Fb0of n a - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat (lp (seqL (S n))) <= EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) /\
      (4100 <= Fb0of n a)%N /\ ((Fb0of n a - 4) mod 4 <= 2)%N /\
      costS n a q <= Z.of_nat g
  | _ => False
  end.
Theorem pinch_irrL_run n a P q g : PinF (FarE P q g) -> IrrL n a (FarE P q g) ->
  exists gd : nat, Z.of_nat gd = gDeath (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q) /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> farS (FarE P q g))) -[tm]->+
    DthAt (S n) (Z.to_N (Fb1I (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q))) true gd
          (farS (FarI (PbS n q) (Z.to_N (Z.of_nat g - costS n a q)) P)).
Proof.
  intros HP HI.
  destruct HP as [HP1 Hq2]. destruct HI as (Hc & Hq4 & Hsz & HF4 & Hmod & Hcost).
  pose proof (pinch_seq n a 0 (XE P q g) Hc (Fin_XE P q g)) as R0.
  rewrite (XE_train P q g (Nat.le_trans 1 2 q (le_S 1 1 (le_n 1)) Hq2)) in R0 at 2.
  assert (Hcost' : costS n a q <= Z.of_N (N.of_nat g)) by (rewrite nat_N_Z; exact Hcost).
  assert (Eg' : Z.to_nat (Z.of_N (N.of_nat g) - costS n a q) = N.to_nat (Z.to_N (Z.of_nat g - costS n a q))) by (rewrite nat_N_Z; lia).
  destruct (Nat.even n) eqn:En.
  - assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact En).
    destruct (irrL_seq_even (S n) (Fb0of n a) q (N.of_nat g) _ Ho HF4 Hmod Hq4 Hsz Hcost' (lin3e61_bnd.Fin_fzV61 P)) as (gd & Eg & R).
    rewrite Nat2N.id, Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
    exists gd. split; [exact Eg|].
    rewrite (DthAt_Ei (S n) _ gd _ (evS_f n En)), farS_I. unfold DthE, Fb0of. exact RR.
  - assert (He : Nat.even (S n) = true) by exact (evS_t n En).
    destruct (irrL_seq_odd (S n) (Fb0of n a) q (N.of_nat g) _ He HF4 Hmod Hq4 Hsz Hcost' (lin3e61_bnd.Fin_fzV61 P)) as (gd & Eg & R).
    rewrite Nat2N.id, Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
    exists gd. split; [exact Eg|].
    rewrite (DthAt_Oi (S n) _ gd _ He), farS_I. unfold DthO, Fb0of. exact RR.
Qed.
Notation costL m Fb1 := (costS m (aEBN m Fb1) (S (qE m))).
Theorem eb_IrrL m Fb1 (a : N) P gg : Nat.even m = false -> a = aEBN m Fb1 ->
  costL m Fb1 <= Z.of_nat gg -> IrrL m a (FarE P (S (qE m)) gg).
Proof.
  intros Em -> Hc. destruct (eb_far m Fb1 Em) as (F1 & F2 & F3 & F4). cbv zeta in F1, F2, F3, F4.
  cbn [IrrL]. split; [exact F3|]. split; [lia|]. split; [exact F4|]. split; [exact F1|]. split; [rewrite F2; lia|exact Hc].
Qed.
Lemma costL_pos m Fb1 : Nat.even m = false -> 0 < costL m Fb1.
Proof.
  intro Em. destruct (eb_far m Fb1 Em) as (_ & _ & _ & F4). cbv zeta in F4.
  apply c0cost_pos.
  exact (irr_size (S (S m)) (seqL (S m)) ltac:(lia) (memo_seq_closed (S m)) (na_seq (S m)) _ _ F4).
Qed.
