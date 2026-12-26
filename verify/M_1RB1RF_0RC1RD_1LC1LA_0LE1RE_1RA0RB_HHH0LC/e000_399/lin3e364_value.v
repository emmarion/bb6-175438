From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r20_round lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e190_merge lin3e208_marker lin3e213_train lin3e214_end lin3e9_inv lin3e361_train lin3e361_end lin3e361_merge lin3e362_count lin3e364_cost lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_ledger q g : (1<=q)%nat -> kap q=(N.of_nat q+2)%N ->
 let x:=p4 q in let z:=shift0 (headI q g) in
 15*independent q g=15*Z.of_nat g+45*Z.of_nat q+109+
  x*(160-1920*(z+2)+4096*x+7680*x).
Proof.
 intros H K x z. destruct (old_word q H) as (_ & W). rewrite K in W.
 pose proof (mass_formula (S q)) as M. unfold trainMass in M.
 pose proof (trv_formula (S q) z) as V. unfold z in V. fold (tailI q g) in V.
 rewrite fourS in V,M. fold x in V,M.
 assert (T:p4 (tailSize q)=4*x*x) by (unfold tailSize;rewrite p4plus,fourS;unfold x;ring).
 unfold independent,valueE,trainBill. rewrite T,cl_P by (discriminate||reflexivity).
 unfold lin3e190_merge.bias,lin3e190_merge.normal,sizeE,tailSize.
 cbn [baseF hc kT tlen tc length]. destruct (W0_facts q H) as (_ & L & _).
 unfold z. ring_simplify in V. ring_simplify. lia.
Qed.
