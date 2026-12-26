From L3 Require lin3e20_zone lin3e714_train.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e83_law.pK.
From L3 Require Import lin3e714_train.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma body_rooms P t h m2 :
 let P2:=Pnx P in let lo:=4*P+45 in let hi:=lin3e714_train.limit P+P+2+m2 in
 5<=t -> t<=P -> h<=P -> m2<=P ->
 64<=lo /\ Pnx P2+36<=lo+t*(P2+3) /\ hi+t*(P2+3)+h+3*P2+14<=lin3e714_train.limit P2.
Proof.
 intros P2 lo hi T0 T H M. unfold lo,hi,P2,lin3e714_train.limit,Pnx. rewrite !Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r t P (4*P+8+3) T) as U.
 pose proof (Nat.mul_le_mono_r 4 t (4*P+8+3) ltac:(lia)) as L.
 split;[lia|]. split;[lia|]. nia.
Qed.
