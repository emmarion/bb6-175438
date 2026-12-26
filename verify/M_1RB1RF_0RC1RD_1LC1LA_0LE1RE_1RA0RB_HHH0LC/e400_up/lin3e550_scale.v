From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e546_gate lin3e38_fin lin3e223_place lin3e504_band lin3e304_many lin3e547_product lin3e547_bounds lin3e92_crossz lin3e83_law lin3e547_unit lin3e311_kappa lin3e305_transfer lin3e305_room lin3e309_factors.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma safe_small ka Q : (6<=ka)%nat -> (Q<=811)%nat -> rootLimit ka Q.
Proof.
 intros K U. apply safe_date;[exact K|].
 assert (A:31000+2*Z.of_nat ka<=pK ka).
 { pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (B:93100+6*Z.of_nat ka<=23*4^Z.of_nat ka).
   { clear Y. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 lia.
Qed.
Local Opaque limitMass.
Lemma root_constant ka : (6<=ka)%nat -> kapT ka 0<=row_scale ka 0.
Proof.
 intro K. destruct (initial_ratio ka K) as (P & _ & T & _).
 pose proof (proj2 (ceiling_bounds ka K)) as B.
 pose proof (proj1 (full_limit ka 1) (safe_small ka 1 K ltac:(lia))) as X.
 change (273269653501*startMass ka<=limitMass ka) in X.
 change (kap2K ka<=68317413376*root_power ka).
 assert (Y:kap2K ka<=startMass ka).
 { unfold startMass,vL,lam2. pose proof (proj1 (due_band ka 0 K ltac:(lia))).
   unfold lo2K in *. lia. }
 lia.
Qed.
Theorem second_ceiling ka : (6<=ka)%nat ->
 threshold ka 1<=2^165*root_power ka^4.
Proof.
 intro K. eapply Z.le_trans.
 - exact (threshold_bound ka 1 (next_constant ka 0 ltac:(lia) (root_constant ka K))).
 - change (2*(lam3*4^Z.of_nat (Pnx (upperP ka)))<=2^165*root_power ka^4).
   rewrite quartic_size. fold (root_power ka).
   replace (2*(lam3*(2^16*root_power ka^4))) with
      (2*lam3*2^16*root_power ka^4) by ring.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;pose proof (proj1 (initial_ratio ka K));lia|vm_compute;discriminate].
Qed.
