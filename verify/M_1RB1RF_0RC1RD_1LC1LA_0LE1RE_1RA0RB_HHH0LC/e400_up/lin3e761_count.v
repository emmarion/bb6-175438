From L3 Require lin3e17_law lin3e22_aend lin3e22_fam lin3e29_chain lin3e35_cst lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e22_fam lin3e29_chain lin3e35_cst lin3e17_law lin3e22_aend.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lin3e35_kap.P0K.
Unset Lia Cache.
Unset Nia Cache.
Lemma counter_upper p K G g : (1<=p)%nat ->
 Z.of_N G<=32*4^Z.of_nat p -> Z.of_N g<=65536*16^Z.of_nat p+4 ->
 Z.of_N (Z.to_N (lin3e29_chain.cntZ p K G g)+3)<=
 65536*16^Z.of_nat p+64*4^Z.of_nat p+3*Z.of_nat p+32.
Proof.
 intros H A B. unfold lin3e29_chain.cntZ.
 rewrite (absQ_G p _ H).
 pose proof (lin3e35_cst.cellsW_le (wFresh (S p))) as W.
 unfold wFresh in W. rewrite blkN_length in W. unfold wFresh.
 pose proof (lin3e17_law.qK_closed (p-1)) as Q.
 replace (S (S (p-1))) with (S p) in Q by lia.
 pose proof (lin3e17_law.LpN_Z p) as L.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q,L by lia.
 pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)).
 pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). lia.
Qed.
