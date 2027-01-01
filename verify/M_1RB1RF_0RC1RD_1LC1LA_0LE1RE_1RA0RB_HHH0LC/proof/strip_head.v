(* The lowered head: a price whose head digit is given up lands in the other half of the register and runs down from there. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_word price_register register_jump size_costs size_level sweep_round train_left word_block word_value register_head.
From L3 Require Import row_visit.
Import ListNotations.
Import sweep_round register_jump price_register word_block word_value(Ew, edg) row_visit size_level size_costs train_left contact_word.
Export register_size(p4, p4_eq, fourS, four_pos, p4plus, compare_p4, p4_div, LpN_Z, Lp_Z, L_A, p4_pred, pow4_lin).
Local Open Scope Z_scope.
Definition marginSize P := 5*Z.of_nat (2*P+1)+16.
Lemma successor_kap q : (1<=q)%nat ->
 (kapG 1 (S q)=1+kapG 2 q)%N.
Proof.
 intro H. pose proof (LpN_ge5 q H).
 exact (kapG_split q 1 1 ltac:(lia)).
Qed.
