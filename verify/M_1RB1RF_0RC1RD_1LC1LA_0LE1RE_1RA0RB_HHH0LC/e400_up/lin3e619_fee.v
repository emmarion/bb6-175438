From L3 Require lin3e213_train lin3e214_end lin3e230_cost lin3e297_threshold lin3e41_tow lin3e42_fast lin3e537_cross lin3e619_balance lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e230_cost lin3e297_threshold lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
From L3 Require Import lin3e619_balance.
Local Open Scope nat_scope.
Local Opaque savedWord lin3e271_full.train_cost mergeFee.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue thirdGap.
From L3 Require Import lin3e297_threshold lin3e214_end.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K.
Local Open Scope Z_scope.
Local Transparent mergeFee.
Lemma fee_bounds f x : RegA (dP f) -> loneAdmission f x ->
 let P:=dP f in 0<mergeFee P x<=3072*p4 (P+P).
Proof.
 intros R A P. destruct (proj2 (lone_range _ _ A)) as [X L].
 pose proof (merge_floor _ _ R X) as F.
 pose proof (cost_merge _ _ R L) as G.
 destruct (cost_child _ R) as (_ & H & B).
 destruct (costs_positive _ (proj1 R)) as [K T].
 rewrite <-p4plus in G,B. pose proof (four_pos (P+P)).
 unfold mergeFee,P. lia.
Qed.
