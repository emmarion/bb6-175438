From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e263_age.
Import ListNotations.
From L3 Require Import lin3e309_factors lin3e312_test lin3e311_bounds lin3e312_root lin3e312_local.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma weight_zero : root_value 5 8 144=weight0.
Proof. unfold weight0. reflexivity. Qed.
Local Opaque root_value local_price pass_weight weight0 weight1 weight2.
Lemma five_three q :
 block_prices 5 8 1 1 144 q <->
 local_price 5 0 (established 8 1 1) 144 weight0 q /\
 local_price 5 1 (established 2 0 1) 36 weight1 (q/4) /\
 local_price 5 2 created 8 weight2 (q/4/4).
Proof.
 unfold block_prices. rewrite weight_zero.
 cbn [prices_fit].
 change (older (established 8 1 1)) with (established 2 0 1).
 change (upperTime (established 8 1 1) 144) with 36.
 rewrite weight_one,weight_two. reflexivity.
Qed.
Theorem five_cutoff q : block_prices 5 8 1 1 144 q <-> q<=51.
Proof.
 rewrite five_three, five_first. split.
 - intros [B [M T]]. destruct (le_dec q 51);[assumption|].
   assert (q=52) by lia. subst q. exfalso. exact (middle_miss M).
 - intro B. split;[lia|].
   assert (L:q/4<13) by (apply Nat.div_lt_upper_bound;lia).
   split;[apply middle_pass;lia|]. apply upper_pass.
   assert (G:q/4/4<4) by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.
Theorem first_miss :
 block_prices 5 8 1 1 144 51 /\ ~block_prices 5 8 1 1 144 52 /\
 local_price 5 0 (established 8 1 1) 144 weight0 52 /\
 ~local_price 5 1 (established 2 0 1) 36 weight1 13 /\
 local_price 5 2 created 8 weight2 3.
Proof.
 split;[exact (proj2 (five_cutoff 51) (le_n _))|].
 split;[intro B;pose proof (proj1 (five_cutoff 52) B) as H;clear -H;lia|].
 split;[exact (proj2 (five_first 52) (le_n _))|].
 exact (conj middle_miss (upper_pass 3 (le_n _))).
Qed.
