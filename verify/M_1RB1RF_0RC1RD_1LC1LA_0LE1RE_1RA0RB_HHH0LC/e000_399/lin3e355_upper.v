From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_cycle lin3e224_balance lin3e224_rear lin3e237_value lin3e238_poly lin3e38_l1c lin3e38_cyc lin3e223_place lin3e223_return lin3e222_child lin3e222_guard.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma carry_four ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 Z.of_N (bOf (above ka) s) mod 4=0.
Proof.
 intros K H A. destruct (carry_data _ _ _ _ _ K H A) as (_ & _ & T).
 unfold outputPsi in T. rewrite (psiO0_K ka K),(uEcQ_K ka K) in T.
 unfold CD in T. fold (pc3 (PK ka)) in T. rewrite !third_ff in T.
 rewrite Z.pow_2_r in T. clear - T. lia.
Qed.
Lemma upper_four ka s g :
 (3<=ka)%nat -> Z.of_N (bOf (above ka) s) mod 4=0 ->
 (0<upperRemainder ka s g)%nat -> ccUK ka<=Z.of_nat g ->
 Z.of_nat (upperRemainder ka s g) mod 4=Z.of_nat g mod 4.
Proof.
 intros K T P Q. unfold upperRemainder,gapUpper in P |- *.
 assert (U:0<=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s) by lia.
 rewrite Z2Nat.id by exact U. unfold afterChild. rewrite Z2Nat.id by lia.
 rewrite (ccU_K ka K). unfold upperCost.
 replace (S (upperP ka)) with (above ka) by (unfold upperP,Pnx,above,childWidth;lia).
 unfold upperP,Pnx,PK in *. clear - T. lia.
Qed.
