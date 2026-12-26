From L3 Require lin3e110_c0 lin3e27_geo lin3e41_tow lin3e555_order lin3e573_order lin3e591_transfer lin3e9_inv.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e41_tow lin3e110_c0 lin3e573_order lin3e555_order.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL mZ lin3e35_kap.P0K lin3e35_kap.PbK.
From L3 Require Import lin3e591_transfer.
Local Open Scope Z_scope.
Lemma center_mark l c r y g a h :
 Z.Even l -> (c+(l-1)*y) mod mZ h=0 ->
 offsetAt h l (vL l c r) (g*a) ->
 exists u,15*(y-r)=g*a+u*mZ h.
Proof.
 intros [q Q] C [v V].
 pose proof (mZ_pos h) as H.
 apply Z.mod_divide in C;[|lia]. destruct C as [s S0].
 assert (A:((l-1)*(15*(y-r)-g*a)) mod mZ h=0).
 { replace ((l-1)*(15*(y-r)-g*a)) with ((15*s-v)*mZ h).
   - apply Z.mod_mul. lia.
   - replace ((15*s-v)*mZ h) with (15*(s*mZ h)-v*mZ h) by ring.
     rewrite <-S0. replace (v*mZ h) with (15*vL l c r+(l-1)*(g*a)) by lia.
     unfold vL. ring. }
 assert (O:Z.odd (l-1)=true) by (apply Z.odd_spec;exists (q-1);lia).
 pose proof (odd_cancel _ _ (S h) O A) as B.
 change ((15*(y-r)-g*a) mod mZ h=0) in B.
 apply Z.mod_divide in B;[|lia]. destruct B as [t T].
 exists t. lia.
Qed.
Lemma gain_offset d r u j h a :
 LvD d -> (j<=u)%nat -> offsetAt h (dlam d) (capital d r) a ->
 offsetAt h (dlam d) (vL (dlam d) (dkap d) (valueAt d r u j)) (gainAt (dlam d) u j*a).
Proof.
 intros D L [v V]. exists (gainAt (dlam d) u j*v).
 fold (capital d (valueAt d r u j)).
 rewrite (mass_mark _ _ _ _ D L).
 rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc,V. ring.
Qed.
