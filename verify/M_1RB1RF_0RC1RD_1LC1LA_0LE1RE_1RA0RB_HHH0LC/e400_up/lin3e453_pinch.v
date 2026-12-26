From BusyCoq Require BB62 Helper.
From L3 Require lin3e136_gap lin3e50_btrain lin3e51_wake.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3d25_train lin3d38_level0 lin3e23_body lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind lin3e16_turn lin3e140_dth lin3e140_gap lin3e452_exit lin3e140_val lin3e453_spec lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition empty_pinch m Fb r :=
 Barr0 (retS (map N.to_nat (pinchK m))
   ([S0]^^(Z.to_nat (a2L m Fb)) *> mk6 *>
    [S0]^^(6 * Lp (qS m - 1)) *> trainR (lin3e51_wake.dts (qS m - 1))
    (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (gd2L m Fb)) *> r))).
Theorem pinch_one m Fb1 X0 g Z :
 let ka:=(S m+2)%nat in
 (2<=X0)%N ->
 30*(Z.of_N X0-6)=L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka))
   (kpZ (P0K ka) (kcK ka)) (kcK ka)
   (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m-1))) ->
 12*Z.of_nat (qS m)<=gd2L m Fb1 /\
 progress tm (plain_return ka (Lres m Fb1) X0 g Z)
   (empty_pinch m Fb1 (last_side ka g Z)).
Proof.
 intros ka HX EL. destruct (specL_form m Fb1) as (ES & HZ & H1 & HL).
 pose proof (plain_spec m Fb1 X0 g Z _ _ ES HX) as RS.
 pose proof (gapL m Fb1 X0 EL) as HG. pose proof (valL m Fb1) as HV.
 assert (Ed : gd2L m Fb1 = Z.of_N X0 - 6 - needL m Fb1).
 { unfold gd2L. cbv zeta. unfold ka in EL. rewrite <- EL. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
 split;[lia|]. unfold empty_pinch. rewrite Ed.
  assert (Hq : (2 <= qS m)%nat) by (unfold qS; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  pose proof (lin3e93_sweep.p4_eq (S (qS m))) as EP.
  assert (HP4 : 0 < 4 ^ Z.of_nat (S (qS m))) by (apply Z.pow_pos_nonneg; lia).
  assert (HP : 0 <= (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m))) by (rewrite EP; nia).
  assert (Hc : (4 <= X0 - 2)%N) by (unfold needL in HG; lia).
  specialize (RS Hc). rewrite LbotL_pin in RS.
  set (G := (X0 - 2 - 4)%N) in *.
  set (Iv := Ew (ZL m Fb1) - Z.of_nat (hL m) * lin3e93_sweep.p4 (S (qS m)) - Z.of_N G).
  assert (Eg : lin3e136_gap.gdead (qS m) Iv = Z.of_N X0 - 6 - needL m Fb1).
  { unfold lin3e136_gap.gdead, Iv, needL, G. lia. }
  set (r:=last_side ka g Z) in *.
  destruct (death_pinch (qS m) (hL m) (ZL m Fb1) (nsL m Fb1) G (map N.to_nat (pinchK m)) r Hq HZ HL H1 Hh (lin3e91_sweep.pinchK_ge2 m) HV
              ltac:(unfold needL, G in *; lia) ltac:(fold Iv; rewrite Eg; unfold needL in *; lia)) as (X & HX2 & EX & RD).
  fold Iv in RD. rewrite Eg in RD.
  assert (Ea : a2L m Fb1 = Z.of_nat X - 2) by (unfold a2L; lia).
  replace (Z.to_nat (a2L m Fb1)) with (X - 2)%nat by lia.
  exact (evstep_progress_trans _ _ _ _ RS RD).
Qed.
