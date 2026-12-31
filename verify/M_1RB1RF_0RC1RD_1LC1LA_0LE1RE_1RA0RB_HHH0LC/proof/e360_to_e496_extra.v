(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d18_to_d26_hand e108_to_xv8_fall e121_to_e202_path e136_to_e608_balance e197_to_e356_size e210_to_e690_price e83_to_e105_model
 r2_to_r6_sym.
From L3 Require lin3e82_word.
Unset Lia Cache. Unset Nia Cache.

Module lin3e484_cash.
Import lin3e82_word lin3e35_kap lin3b1_jump lin3e205_arrival lin3e360_gap lin3e136_gap lin3e360_lower lin3e108_end lin3s7_blk lin3e83_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma opening_cells ka : (3<=ka)%nat -> cellsW (wFresh (PK ka))=(N.of_nat (PK ka)+2)%N.
Proof.
 intro K. assert (P:(1<=PK ka)%nat) by (unfold PK;lia).
 pose proof (UKg_fresh _ P). pose proof (UKg_gen _ P) as E. rewrite LpN_eq,(kap_K ka K) in E. lia.
Qed.
Lemma old_backoff ka i : (3<=ka)%nat ->
 15*(arriveV ka i+bk (baseE ka))=fee15 ka i.
Proof.
 intros K. rewrite <-(value_fee ka i K), back_cost by (unfold baseE;lia).
 replace (baseE ka-1)%nat with (PK ka) by (unfold baseE,PK;lia).
 rewrite (opening_cells ka K).
 unfold pK. assert (showE:Z.of_nat (baseE ka)=2*Z.of_nat (P0K ka)+3) by (unfold baseE;lia).
 assert (R:Z.of_nat (PK ka)=2*Z.of_nat (P0K ka)+2) by (unfold PK;lia). lia.
Qed.
End lin3e484_cash.

Module lin3e494_front.
Import lin3e212_merge lin3e35_kap lin3k_phi lin3d25_train lin3d28_dd.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation stripe := lin3e221_blocks.blocks.
Definition placed ka i t l w r :=
 walkS l (stripe ka i t) (N.of_nat (6*Lp (PK ka)+2)) (train Long (PK ka) w r).
Definition returned ka i t l m r :=
 walkS l (stripe ka i t) (N.of_nat (5+m)) r.
End lin3e494_front.

Module lin3e485_clock.
Import lin3e220_choice lin3e221_place.
Local Open Scope Z_scope.
Definition reserve10 ka := lowerGap ka 8 0 (N.of_nat (5+countM ka 6 2)).
End lin3e485_clock.
