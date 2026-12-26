From L3 Require lin3e223_place lin3e227_upper lin3e27_geo lin3e318_three lin3e41_inv lin3e41_tow lin3e555_order lin3e573_order lin3e697_bridge.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e41_tow lin3e223_place lin3e227_upper lin3e555_order lin3e697_bridge lin3e573_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate Z.pow.
From L3 Require Import lin3e41_inv lin3e318_three.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow lin3e573_order.valueAt.
Lemma spec_mark k h c a b t e n j x y z r C m :
 let d:=d2T k h c a b t e n j x y z in
 LvD d -> rapid d -> (m<=C)%nat ->
 vL lam2 a (tollL (upperP k))<=gainAt lam2 C m*vL lam2 a r ->
 tollL (dP d)<=valueAt d r C m.
Proof. intros d D R J H. exact (proj1 (paid_mass d r C m D R J H)). Qed.
