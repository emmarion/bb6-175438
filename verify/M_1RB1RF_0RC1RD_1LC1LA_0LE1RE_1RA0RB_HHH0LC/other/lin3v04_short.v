From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e774_residue lin3e38_sz lin3e775_bill lin3e775_walk lin3e17_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Lemma short_token_large n T : RegSz n -> T<0 -> 8*scale n<=shortToken n n T.
Proof.
 intros HR Neg. unfold shortToken,shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL. pose proof (A_big n HR) as EB.
 fold (scale n) in EL,EB.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
   replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
   rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 fold (scale (S n)) in EcK. rewrite E3,scaleS in EcK.
 assert (N1:(1<=n)%nat) by (pose proof (proj1 HR);lia).
 assert (E2:16*scale (n+n-2)=scale n*scale n).
 { replace (n+n-2)%nat with ((n-1)+(n-1))%nat by lia. rewrite scale_add.
   replace n with (S (n-1)) at 3 4 by lia. rewrite scaleS. ring. }
 rewrite (scaleS n).
 pose proof (N2Z.is_nonneg (qK (n-1))) as Q0.
 revert EcK EL EB E2 Q0. generalize (cK n) (Z.of_N (LpN n)) (scale (n+n-2)) (Z.of_N (qK (n-1))) (scale n).
 intros cK L s2 qk X EcK EL EB E2 Q0.
 assert (H1:X*(3*L)=X*(4*X-1)) by (rewrite EL;reflexivity).
 assert (X0:0<=X) by lia.
 assert (H2:X*T<=X*(-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.
