From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e35_kap lin3e36_res lin3e36_resK lin3e115_entry lin3e220_front lin3e221_blocks lin3e203_ret lin3e366_join lin3e364_test lin3e363_gap lin3e362_gate lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regularBudget ka d :=
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z.
Definition regularTests ka a nn k0 u k :=
 5<=i0K ka /\ i0K ka+a=6 /\ fitsK ka nn /\ a+8<=nn /\
 can_enter ka a /\ permit3 ka (i8K ka a) /\ exceeds ka a /\
 allowed ka a k0 u k /\ token_floor ka 10 1 /\ enables ka 12 1.
Lemma budget_start ka d : regularBudget ka d ->
 (0<=d /\ power (next_size (P0K ka))<=d)%Z.
Proof.
 unfold regularBudget,power. rewrite <-!p4_eq.
 pose proof (four_pos (next_size (P0K ka)+3)).
 pose proof (four_pos (depthD ka+3)). lia.
Qed.
