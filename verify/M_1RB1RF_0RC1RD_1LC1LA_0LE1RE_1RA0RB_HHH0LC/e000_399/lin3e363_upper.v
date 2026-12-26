From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e190_merge lin3e208_marker lin3e212_upper lin3e200_size lin3e213_train lin3e214_end lin3e361_train lin3e361_end lin3e361_merge lin3e362_count lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma return_cost q g : short_space q g ->
 let x:=p4 q in let y:=Z.of_nat q in
 Z.of_nat (trainBill q g)<=20*x.
Proof.
 intros (H & L & G) x y.
 pose proof (train_cost (dtsN (S q))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S q)) as M. rewrite <-p4_eq in M.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as A. rewrite <-p4_eq in A.
 destruct (W0_facts q ltac:(lia)) as (_ & W & _).
 unfold trainBill. rewrite cl_P by (discriminate || reflexivity).
 cbn [hc tlen kT tc length]. pose proof (lin3e35_cst.cellsW_le (W0 q)).
 rewrite fourS in G,M. unfold x. lia.
Qed.
Lemma return_upper q g : short_space q g ->
 let x:=p4 q in let y:=Z.of_nat q in
 15*independent q g <=4096*(x*x)+1920*x*(Z.of_nat g+5*y+12).
Proof.
 intros F x y. pose proof (return_cost _ _ F) as U.
 destruct F as (H & L & G).
 destruct (W0_facts q ltac:(lia)) as (_ & _ & _ & _ & _ & W).
 pose proof (cw0_le q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as A. rewrite <-p4_eq in A.
 rewrite fourS in W. fold x y in W,A,U.
 assert (J:4*x-5*y-10-Z.of_nat g<=shift0 (headI q g)).
 { unfold shift0,headI,y in *. destruct (Nat.even (bres (Ew (W0 q)-Z.of_nat g)));lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) J) as K.
 pose proof (trv_formula (S q) (shift0 (headI q g))) as V. fold (tailI q g) in V.
 rewrite fourS in V. fold x in V.
 assert (T:p4 (tailSize q)=4*x*x) by (unfold tailSize;rewrite p4plus,fourS;unfold x;ring).
 unfold independent,valueE. rewrite T.
 unfold lin3e190_merge.bias,lin3e190_merge.normal,sizeE,tailSize. cbn [baseF tlen tc length].
 ring_simplify in K. ring_simplify in V. ring_simplify. unfold y in *. lia.
Qed.
