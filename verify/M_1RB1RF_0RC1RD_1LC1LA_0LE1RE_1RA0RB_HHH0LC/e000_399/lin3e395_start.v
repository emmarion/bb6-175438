From L3 Require perf04_lp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e36_res lin3e72_ind lin3e95_odd lin3e72_join lin3e77_i5 lin3e109_inst lin3e35_cst lin3e395_join lin3e395_wake lin3e395_band lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cell_cap w : length w=(2*lp (seqL 2)+5)%nat ->
 (cellsW w<=23547)%N.
Proof. rewrite perf04_lp.lp3_eq. intro L. pose proof (cellsW_le w) as H. rewrite L in H. exact H. Qed.
Lemma small_wake fb : wakeCost 2 fb<=p4 20000.
Proof.
 destruct (spec_odd 3 (seqL 2) ltac:(lia) eq_refl (memo_seq_closed 2) fb)
   as (A & _ & _ & L & _).
 rewrite state5 in A.
 apply (f_equal (fun x=>match x with Some ((_,_,c),_)=>c | None=>0%N end)) in A.
 cbv beta iota in A.
 unfold wakeCost. cbv zeta.
 rewrite <-A.
 rewrite count5. change (1958-i0K (3+2)-1)%nat with 1953%nat.
 rewrite G5,perf04_lp.lp3_eq.
 change (3+2)%nat with 5%nat. rewrite l5_g,l5_h.
 exact (seed_bound _ _ eq_refl (cell_cap _ L)).
Qed.
Lemma small_start fb : initial_width 2 fb<=p4 20000+100000.
Proof.
 unfold initial_width. rewrite perf04_lp.lp3_eq.
 change (Z.of_nat (S (4*3922+11))) with 15700. pose proof (small_wake fb). lia.
Qed.
