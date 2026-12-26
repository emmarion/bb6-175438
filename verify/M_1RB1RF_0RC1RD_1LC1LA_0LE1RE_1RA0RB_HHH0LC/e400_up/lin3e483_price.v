From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3b1_jump lin3e35_cst lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e36_ar lin3e196_short lin3e196_born lin3e38_lvk lin3e212_bill lin3e197_turn lin3e213_train lin3e356_width lin3e354_birth lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sent_band ka i c : 3<=ka -> S i<=i0K ka -> birth_cost (P0K ka) c ->
 let z:=p4 (P0K ka) in
 (0<=sentE ka i c-arriveV ka i-p4 (S (baseE ka))<=300*z)%Z.
Proof.
 intros H J B z. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 rewrite fourS in N. unfold sentE,offsetE,z,baseE. fold u. lia.
Qed.
Local Open Scope Z_scope.
Lemma small_strength l W E A s :
  21 <= l -> 1 <= E -> 5*A+1=E ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  16*(4*cz l*W*E - 4*W + 2*s - 8)<=W*W.
Proof.
  intros Hl He Ha HW Hs. unfold cz in *.
  assert (T : 3*l+1 <= (3*l+1)*E) by nia.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  assert (B : 0 <= s <= W) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  assert (C:64*((348+120*(3*l+1))*E)*W<=W*W) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma small_every_index ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 4*strength ka i<=p4 (P0K ka).
Proof.
 intros H I.
 assert (W:65536*((3*Z.of_N (lK ka)+1)*Z.of_N (16^N.of_nat i))<=Z.of_N (WK ka)).
 { pose proof (Pb_val ka H) as B. pose proof (lin3e36_res.lK_lin ka H) as L.
   pose proof (lK_ge ka H) as G. unfold i0K in I.
   pose proof (Nat.Div0.mul_div_le ka 2).
   pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
   rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
   rewrite <- (uZ ka H). lia. }
 pose proof (small_strength _ _ _ _ _ (lZ ka H) (o_E1 ka i H I)
    (o_AE ka i H I) W (o_sZ ka i H)) as T.
 pose proof (WWZ ka H) as M. rewrite <-p4_eq,fourS in M. unfold strength. lia.
Qed.
Local Open Scope nat_scope.
Lemma strength_jump ka i : 3<=ka -> i+3<=i0K ka ->
 let z:=p4 (P0K ka) in
 (200<=atV ka (i+2)-atV ka i /\
  4*(atV ka (i+2)-atV ka i)<=z)%Z.
Proof.
 intros K J z. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (fresh_bounds ka (S i) K ltac:(lia)).
 pose proof (growth ka (S i) K ltac:(lia)).
 pose proof (growth ka (S (S i)) K ltac:(lia)).
 pose proof (gap_range ka i K ltac:(lia)).
 pose proof (gap_range ka (i+2) K ltac:(lia)).
 unfold atV. replace (i+2) with (S (S i)) in * by lia.
 unfold PbK in *. split;[lia|]. pose proof (small_every_index ka (S (S (S i))) K ltac:(lia)) as V. unfold z. lia.
Qed.
