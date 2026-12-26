From L3 Require lin3e38_lvl lin3e40_l3 lin3e437_six lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e596_link lin3e653_start lin3e725_tag lin3e734_prices.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e38_lvl lin3e565_seed lin3e565_tail lin3e566_core lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e734_prices lin3e40_l3 lin3e437_six lin3e554_source lin3e596_link lin3e653_start.
Local Open Scope nat_scope.
Local Opaque initialUpper horizonX.
Theorem second_prices k :
 let x:=horizonX k in
 7<=k -> 9<=x -> x mod 4=0 ->
 paidWindow (secondD k) (initialUpper k) (localDate (thirdLength x)).
Proof.
 intros x K L D. apply paid_window.
 - exact (plain_second _ K).
 - change (4*M3K k<=4^Z.of_nat (PL k 2))%Z. unfold M3K.
   pose proof (Nat2Z.is_nonneg (PL k 2)). lia.
 - intros i A. apply (regular_paid3 k x i ltac:(lia) (computed_second k K)).
   pose proof (third_tail x L). pose proof (Nat.div_mod x 4 ltac:(lia)).
   unfold thirdDate,localDate in *. lia.
Qed.
