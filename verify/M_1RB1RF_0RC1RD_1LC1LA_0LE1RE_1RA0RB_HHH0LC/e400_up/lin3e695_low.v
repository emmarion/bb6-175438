From L3 Require lin3e257_measured lin3e39_inst lin3e40_w4 lin3e41_fin lin3e437_six lin3e504_class lin3e504_hist lin3e530_ledger lin3e548_cut lin3e550_first lin3e554_source lin3e565_tail lin3e566_law lin3e573_order lin3e596_marker lin3e597_cut lin3e597_fund lin3e597_order lin3e597_permit lin3e641_early lin3e641_seed lin3e650_second lin3e650_third lin3e658_lower lin3e669_origin lin3e695_turn lin3e9_inv.
From L3 Require Import lin3e530_ledger.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_inst lin3e550_first lin3e573_order lin3e9_inv lin3e641_seed.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
From L3 Require Import lin3e40_w4 lin3e41_fin.
Local Open Scope nat_scope.
Local Opaque lamT kapT lin3e38_lvl.PL lin3e9_unit.AP lin3e15_cross.WokG mZ.
From L3 Require Import lin3e641_early lin3e641_seed lin3e650_second lin3e650_third lin3e566_law lin3e596_marker lin3e597_fund lin3e597_permit lin3e597_order lin3e597_cut lin3e550_first lin3e554_source lin3e565_tail lin3e437_six.
Local Open Scope nat_scope.
Local Opaque firstPrice thirdValue initialUpper thirdLength.
From L3 Require Import lin3e658_lower lin3e41_fin lin3e257_measured lin3e669_origin lin3e504_hist lin3e504_class lin3e548_cut.
Local Open Scope nat_scope.
Local Transparent lin3e38_lvl.PL.
From L3 Require Import lin3e695_turn.
Local Open Scope nat_scope.
Local Opaque capital lin3e570_row.rowPrice lin3e695_drop.linedUp.
Lemma root_marks k C :
 7<=k -> lin3e548_cut.firstOver k C ->
 markedFrom (lowD k 3) (lin3e504_hist.due k 0) C.
Proof.
 intros K F Q j L J.  pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le C 2).
   rewrite bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Lemma second_marks k x :
 7<=k -> firstPrice k x -> markedFrom (secondD k) (initialUpper k) x.
Proof.
 intros K X.
 pose proof (proj1 (proj1 (second_loss k x K X))) as D.
 pose proof (early_limit k (k-7) x ltac:(lia) X) as A.
 pose proof (age_floor (S (S (S (k-7))))).
 apply (marked_later (secondD k) (initialUpper k) x D (hres3_T k ltac:(lia))). intros j J.
 unfold valueAt. rewrite scale3_here,offset3_here.
 exact (proj2 (lin3e596_marker.marker_class k x j ltac:(lia) ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))
   ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
Qed.
Lemma third_marks k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 markedFrom (d4K k 0 0 0) (thirdValue k 0) y.
Proof.
 intros K X Y L.
   pose proof (proj1 (proj1 (third_loss k x y K X Y L))) as D.
   pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as A.
   pose proof (age_floor (S (k-7))).
   pose proof (Nat.Div0.mul_div_le (y-9) 4). change (S (bound_age (S (k-7)))<=(y-9)/4) in A.
   apply (marked_later (d4K k 0 0 0) (thirdValue k 0) y D (hres4_T k ltac:(lia))). intros j J.
   change ((passAt (lamT 2) (kapT k 2) (thirdValue k 0) y j mod mZ (k+9)=c4h k)%Z).
   pose proof (Nat.Div0.mul_div_le y 2).
   rewrite (at_regular k x y j ltac:(lia) X L),(age_regular k x y j ltac:(lia) X L ltac:(lia)).
   apply fourth_regular;lia.
Qed.
