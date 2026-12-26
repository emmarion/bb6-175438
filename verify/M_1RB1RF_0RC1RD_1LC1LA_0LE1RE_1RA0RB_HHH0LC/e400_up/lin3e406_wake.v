From L3 Require perf04_lp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e15_psi lin3e9_unit lin3r20_jumpc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e72_ind lin3e95_odd lin3e106_ea lin3e72_join lin3e77_i5 lin3e64_end lin3e109_inst lin3e395_join lin3e395_wake lin3e0_fastphi.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cell5 := cellsW (blkW 7849 (e4b_s - 1)).
Lemma recover_cells w q s :
 okG w -> length w=q -> stOf q false (idx w)=s ->
 cellsW w=cellsW (blkW q (s-1)).
Proof.
 intros H <- <-. rewrite blkW_eq. unfold stOf.
 change (offR _ _) with 1%N. rewrite N.add_sub.
 rewrite (proj2 (proj2 (okG_blk _ H))). reflexivity.
Qed.
Lemma wake5 fb :
 wakeCost 2 fb = WkGen e4b_n cell5 1 (N.to_nat e4b_G) 7847 7849 15699 +
 Z.of_N e4b_g2 + Z.of_N e4_h.
Proof.
 destruct (spec_odd 3 (seqL 2) ltac:(lia) eq_refl (memo_seq_closed 2) fb)
   as (A & Ok & _ & L & _).
 rewrite state5 in A. pose proof A as J.
 apply (f_equal (fun x=>match x with Some ((_,s,_),_)=>s | None=>0%N end)) in J.
 cbv beta iota in J.
 assert (C:cellsW (ZfO 3 (seqL 2) fb)=cell5).
 { unfold cell5. apply recover_cells;[exact Ok|rewrite perf04_lp.lp3_eq in L;exact L|rewrite perf04_lp.lp3_eq in J;symmetry;exact J]. }
 apply (f_equal (fun x=>match x with Some ((_,_,c),_)=>c | None=>0%N end)) in A.
 cbv beta iota in A.
 unfold wakeCost. cbv zeta. rewrite C,<-A.
 rewrite count5. change (1958-i0K (3+2)-1)%nat with 1953%nat.
 rewrite G5,perf04_lp.lp3_eq.
 change (3+2)%nat with 5%nat. rewrite l5_g,l5_h.
 reflexivity.
Qed.
