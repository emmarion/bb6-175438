From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e136_gap lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e36_ar lin3e196_spill lin3e93_sweep lin3e197_turn.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma space2 ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  65536 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (Pb_val ka H) as B. pose proof (lK_lin ka H) as L.
  pose proof (lK_ge ka H) as G. unfold i0K in I.
  pose proof (Nat.Div0.mul_div_le ka 2).
  pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma safe_range l W E A p s :
  21 <= l -> 1 <= E -> 5*A+1=E -> p=23*l+4 ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  64*p+100 <= 4*cz l*W*E - 4*W + 2*s - 8 /\
  64*(4*cz l*W*E - 4*W + 2*s - 8) + 1024*p+1024 <= W*W.
Proof.
  intros Hl He Ha Hp HW Hs. unfold cz in *.
  assert (T : 3*l+1 <= (3*l+1)*E) by nia.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  assert (V : 5 <= (348+120*(3*l+1))*E) by nia.
  assert (B : 0 <= s <= W) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  assert (C : 512*((348+120*(3*l+1))*E)*W <= W*W) by nia.
  split; nia.
Qed.
Theorem first_room ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  64*Z.of_nat (P0K ka)+100 <= strength ka i /\
  64*strength ka i + 1024*Z.of_nat (P0K ka)+1024 <= p4 (S (P0K ka)).
Proof.
  intros H I. rewrite p4_eq, (WWZ ka H). unfold strength.
  apply safe_range with (A:=Z.of_N (Ai i)); [exact (lZ ka H)|exact (o_E1 ka i H I)|
   exact (o_AE ka i H I)|exact (PZ ka H)|exact (space2 ka i H I)|exact (o_sZ ka i H)].
Qed.
Lemma first_scale p : (1<=p)%nat -> 2*Z.of_nat (gap1 p) = p4 (S p)-4.
Proof.
  destruct p; [lia|]. intros _. unfold gap1. replace (S p-1)%nat with p by lia.
  rewrite base_scale, p4_Lp. lia.
Qed.
Definition left_gap ka i c := (Z.to_nat (farGap ka i) - c)%nat.
Theorem enabled ka i c : (3<=ka)%nat -> (i<=i0K ka)%nat -> (c<=4)%nat ->
  permit (P0K ka) (left_gap ka i c).
Proof.
  intros H I C.
  pose proof (first_room ka i H I) as B.
  pose proof (PZ ka H). pose proof (lZ ka H).
  assert (P : (2<=P0K ka)%nat) by lia.
  pose proof (first_scale _ ltac:(exact (Nat.le_trans _ _ _ (le_S _ _ (le_n 1)) P))) as J.
  pose proof (p4_Lp (P0K ka)) as A.
  pose proof (cw0_le (P0K ka) ltac:(lia)) as T.
  pose proof (proj1 (cOv_spec (PbK ka))) as U.
  pose proof (lin3e35_cst.cellsW_le (blk (PbK ka) 0)) as D. rewrite blk_len in D.
  unfold permit, surplus, left_gap, farGap, costE, lin3r20_round.gB, bk,offh.
  change 0%N with (N.of_nat 0). rewrite blkN_eq. cbn [Nat.eqb].
  replace (S (P0K ka)-1)%nat with (P0K ka) by lia.
  unfold PbK in *. repeat split; lia.
Qed.
Lemma shrink_info p G : permit p G ->
  (N.of_nat (shrink p G) mod 4 = 2)%N /\
  Ew (W0 p) - Z.of_nat (shrink p G) =
     p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4 /\
  4 ^ Z.of_nat (p-1) + 12*Z.of_nat (p+(p-1)+2) <= Ew (W0 p) - Z.of_nat (shrink p G).
Proof.
  intros (P & _ & L & U). pose proof (first_scale p ltac:(lia)) as D.
  pose proof (small_bk p ltac:(lia)) as S0.
  pose proof (p4S p) as T. rewrite <- !p4_eq in T.
  pose proof (p4S (p-1)) as M. replace (S (p-1)) with p in M by lia. rewrite <- p4_eq in M.
  destruct (Ew4 (W0 p)) as [x H].
  assert (E : Z.of_nat (shrink p G) =
    Z.of_nat (gap1 p) - 4*surplus p G - 4 - bk (S p) 1).
  { unfold shrink. rewrite Z2Nat.id; lia. }
  split; [|split; lia].
  apply N2Z.inj. rewrite N2Z.inj_mod, nat_N_Z.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4.
  symmetry. apply (Z.mod_unique _ _ (2*4^Z.of_nat (p-1) - 2 - surplus p G - 4*4^Z.of_nat (p-1) + x)).
  - left. lia.
  - lia.
Qed.
