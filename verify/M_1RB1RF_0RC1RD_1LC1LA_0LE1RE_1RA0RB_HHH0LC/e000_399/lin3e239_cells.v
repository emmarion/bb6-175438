From L3 Require lin3e82_word.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3e9_inv lin3e16_child lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e216_room.
Import ListNotations.
From L3 Require Import lin3d14_kappa lin3d31_orbit lin3e200_size lin3e136_gap lin3e107_cfold lin3e35_cst lin3e212_upper lin3e233_word lin3e233_pass lin3e233_mark lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma even_cells p rho : cE p rho<=9*Z.of_nat p+8.
Proof.
 unfold cE. rewrite <-phiE_N,rl_enc,len_phiE. unfold phiE. cbn [dsum].
 rewrite lin3d14_kappa.dsum_app. cbn [dsum].
 pose proof (lin3d14_kappa.dsum_dg_le (blk p (N.to_nat rho))) as B.
 rewrite blk_len in B. lia.
Qed.
Lemma odd_cells q s : Z.of_nat (cellsFN (FO q t1) s)=cO q s+1.
Proof. rewrite cellsO. unfold cO. rewrite <-phiO_N. lia. Qed.
Lemma object_bound q p I X z b :
 scales3 q p -> Rep (firstOdd q I) X (N.of_nat z) ->
 Z.of_nat (clS (firstOdd q I) X+olen1 (lastObj p b))<=Z.of_nat b+64*p4 q.
Proof.
 intros (A & J) (_ & L & _).
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq in C.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold firstOdd,lastObj. cbn [clS olen1]. rewrite Nat2N.id.
 rewrite cl_P by (discriminate || reflexivity). cbn [lin3e82_word.hc tlen kT tc length].
 pose proof (lin3e35_cst.cellsW_le X). lia.
Qed.
