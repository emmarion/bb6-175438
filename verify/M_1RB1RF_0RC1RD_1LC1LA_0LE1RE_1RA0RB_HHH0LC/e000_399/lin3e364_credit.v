From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e17_law lin3e89_arr lin3e89_pop lin3e213_train lin3e356_width lin3e360_pair lin3e360_head lin3e360_gap lin3e364_offset lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fixed ka i a :=
 strength ka i-2*gZ ka a-12*pZ ka-4*Z.of_nat (baseE ka)-39.
Theorem credit_closed ka i a c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 creditA ka i a c=Z.of_nat (pair_width ka i)+fixed ka i a+
 32*p4 (P0K ka)*(KzK ka a-atV ka i).
Proof.
 intros K J C.
 pose proof (offset_exact ka i c K J C) as O.
 pose proof (residual ka i a K).
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (p4_Lp (P0K ka-1)) as A. replace (S (P0K ka-1)) with (P0K ka) in A by lia.
 pose proof (lin3e17_law.LpN_Z (P0K ka)) as T. rewrite <-p4_eq in T.
 cbv zeta in O. rewrite fourS in O,T. unfold creditA,sentE,roomK,fixed. lia.
Qed.
