From L3 Require lin3b1_jump lin3e16_child lin3e190_merge lin3e20_zone lin3e230_cost lin3e233_middle lin3e237_value lin3e239_cells lin3e257_div lin3e276_enter lin3e93_sweep lin3r13_psi lin3t_round.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e20_zone lin3e276_enter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e16_child.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e230_cost lin3e233_middle lin3e239_cells lin3e237_value lin3e257_div lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque price3 token psi p4.
Definition difference P x g gf :=
 price3 P x g/15-Z.of_N (Z.to_N (thirdGap P gf)).
Definition stopValue P x g gf :=
 let q:=S (Pnx P) in
 difference P x g gf-p4 (S q)+4*Z.of_nat q+9.
Definition stopMass P x g gf :=
 Z.to_nat (token P x g-5-difference P x g gf).
Lemma stop_numbers P x g gf u m :
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 measured_child P x g u m ->
 atOdd q u G=stopValue P x g gf /\
 mass (FO q t1) u (N.to_nat m) (N.to_nat G)=stopMass P x g gf.
Proof.
 intros q G (_ & A & B). fold q in A.
 assert (D:price3 P x g/15=psi (FO q tE) u).
 { rewrite <-A,Z.mul_comm,Z.div_mul by lia. reflexivity. }
 unfold stopValue,stopMass,difference. fold q G. rewrite D. split;[reflexivity|].
 unfold mass. rewrite <-B,psiO_cells. pose proof (lin3e239_cells.odd_cells q u).
 lia.
Qed.
