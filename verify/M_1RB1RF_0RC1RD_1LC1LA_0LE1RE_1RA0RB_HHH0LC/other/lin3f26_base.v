From L3 Require lin3e20_zone lin3e223_place lin3e38_lvl lin3e40_l3 lin3e41_tow lin3e437_six lin3e554_source lin3e570_block lin3e570_row lin3e596_link lin3e653_start lin3e722_price lin3e725_tag.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e722_price.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e596_link lin3e653_start lin3e570_row lin3e570_block lin3e725_tag lin3e722_price.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Lemma second_early k i :
 7<=k -> 1<=i -> i<horizonX k ->
 earlyPrice (Pnx (upperP k)) (rowPrice (secondD k) (initialUpper k) i).
Proof.
 intros K I U.
 pose proof (regular_paid3 k _ i ltac:(lia) (computed_second k K) U) as F.
 destruct (price_bounds _ _ _ F) as [L M].
 assert (B:(4*dM (secondD k)<=4^Z.of_nat (Pnx (upperP k)))%Z).
 { change (4*M3K k<=4^Z.of_nat (PL k 2))%Z. unfold M3K.
   pose proof (Nat2Z.is_nonneg (PL k 2)). lia. }
 split;[exact L|]. split;[lia|].
 exact (plain_digit _ _ i (i/2) (plain_second k K)
   ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
