(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e106_to_e194_cut e109_to_e109_inst e26_to_e485_digits e395_to_e761_measure e50_to_e87_run e55_to_e63_step
 e56_to_e57_ev e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e77_to_e77_i5 e77_to_perf_ta e79_to_e455_front.
From L3 Require perf04_lp.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e395_wake.
Import lin3e63_step lin3e72_ind lin3e106_ea lin3e77_real lin3e77_i5 lin3e74_rec lin3e64_end lin3e81_inst lin3e35_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma count5 : lin3e63_step.kOf (seqL 2) = 1958%nat.
Proof. rewrite seq2_eq,setM_kOf. exact lin3z06_k5.k5v. Qed.
Lemma state_set m l a b fb :
 specO m (setM l a b) fb=specO m l fb.
Proof. unfold specO. rewrite setM_kOf. reflexivity. Qed.
Lemma state_any m l fb :
 (0<lin3e63_step.kOf l)%nat -> specO m l fb = specO m l 0.
Proof.
 intro H. unfold specO. destruct (lin3e63_step.kOf l);[lia|reflexivity].
Qed.
Lemma state5 fb : specO 3 (seqL 2) fb=Some (e4b_st,4%N).
Proof.
 rewrite seq2_eq,state_set,state_any;[exact spec5|rewrite lin3z06_k5.k5v;lia].
Qed.
Lemma upper_wake ns cw g u v : (cw<=23547)%N ->
 WkGen ns cw 1 (N.to_nat g) 7847 7849 15699 + u + v <=
 Z.of_N ns + Z.of_N g + u + v + 200000.
Proof.
 intro C. unfold WkGen. rewrite N_nat_Z.
 pose proof (kapG_le 2 7847) as L.
 change (Z.of_nat 7847) with 7847. change (Z.of_nat 7849) with 7849.
 change (Z.of_nat 15699) with 15699. change (3*N.of_nat 7847)%N with 23541%N in L.
 lia.
Qed.
Lemma seed_bound ns cw :
 ns=e4b_n -> (cw<=23547)%N ->
 WkGen ns cw 1 (N.to_nat e4b_G) 7847 7849 15699 +
 Z.of_N e4b_g2+Z.of_N e4_h <= p4 20000.
Proof.
 intros -> B. eapply Z.le_trans;[apply upper_wake;exact B|].
 vm_compute. discriminate.
Qed.
End lin3e395_wake.

Module lin3e406_wake.
Import lin3s7_blk lin3e15_psi lin3e9_unit lin3r20_jumpc lin3e36_res lin3e72_ind lin3e95_odd lin3e106_ea lin3e72_join lin3e77_i5 lin3e64_end
 lin3e109_inst lin3e395_join lin3e395_wake lin3e0_fastphi.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
End lin3e406_wake.

Module lin3e395_start.
Import lin3s7_blk lin3e56_memo lin3e36_res lin3e72_ind lin3e95_odd lin3e72_join lin3e77_i5 lin3e109_inst lin3e35_cst lin3e395_join lin3e395_wake
 lin3e395_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
End lin3e395_start.
