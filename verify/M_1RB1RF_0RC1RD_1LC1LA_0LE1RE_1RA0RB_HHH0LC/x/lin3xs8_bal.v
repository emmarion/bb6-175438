From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e16_turn lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_rear lin3e703_open lin3e703_balance lin3xs8_carry lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xs8: the balance after a full merge with the wide child test.  Not a statement that the machine never halts. *)
Theorem carry_balance_w ka i t j d s m u v :
 (3<=ka)%nat -> carryGates ka i t -> carryWide ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 (Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)))%Z.
Proof.
 intros K H J A B.
 destruct (base_data _ _ _ _ _ K H A) as (L & X & _).
 assert (U:(15*Z.of_N (bOf (above ka) u)=outputPsi ka (remT ka j (2+d))-15*psiO0K ka+15*uEcQK ka)%Z).
 { destruct (base_child _ _ _ K (proj1 J)) as (P & _).
   destruct B as (U' & T & _). rewrite (bOf_psi _ _ U'),<-P,<-T. unfold above,childWidth. lia. }
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ K X) as R.
 unfold newGap,upperReturn. rewrite (base_rear _ _ _ _ K (proj1 J) L).
 clear - U R. lia.
Qed.