From L3 Require lin3e27_geo lin3e41_tow lin3e570_row lin3e573_order lin3e586_gain lin3e641_rate lin3e641_seed lin3e641_shift.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e586_gain lin3e641_seed.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e570_row.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e641_rate lin3e573_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital lin3e634_seed.next_input rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e641_shift.
Local Open Scope nat_scope.
Lemma credit_high k i d r a u :
 3<=k -> rowCredit k i d r a -> LvD d -> dM d=ceiling (dP d) ->
 u<=bound_age a -> (rowPrice d r u<=dM d)%Z.
Proof.
 intros K (P & L & C & H) D M U.
 apply (proj2 (price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
 change (capital d (valueAt d r u (u/2))<vL (dlam d) (dkap d) (dM d+1))%Z.
 rewrite mass_mark by (assumption || (apply Nat.div_le_upper_bound;lia)).
 rewrite M,P,L,C. exact (covered_price k i _ _ _ K H U).
Qed.
