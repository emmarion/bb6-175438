From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_cycle lin3e224_rear lin3e218_pair lin3e221_moves lin3e222_five lin3e223_place lin3e223_return lin3e220_choice lin3e38_sz lin3e115_entry lin3e221_partial lin3e213_train lin3e218_return lin3e355_mass lin3e221_loop lin3e355_upper lin3e355_merge lin3e355_count.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem first_four n nn a v g h i t s m :
 let ka:=level n in
 let r:=residueM ka (i10K ka a) 3 (realGap n a v g) in
 ready_pair n nn a v g h -> gates ka i t -> carryData ka i t s m ->
 Z.of_nat (upperRemainder ka s r) mod 4=
 (Z.of_nat v+Z.of_nat g+correction ka a) mod 4.
Proof.
 intros ka r H J C. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (actual_carry _ _ _ _ _ _ H) as (B & _ & _ & R). fold ka r in R.
 pose proof (four_pos (depth n)) as F.
 destruct (pay_bound ka (depth n) r K (deep_enough n) R) as (D & Q).
 pose proof (proj1 C) as S1. rewrite upperSize in S1.
 destruct (enough_upper _ _ _ _ (regP2 ka K) S1 (deep_upper n) Q) as (U & _).
 rewrite upper_four by (try exact K;try exact D;try exact (carry_four _ _ _ _ _ K J C);
   unfold upperRemainder,upperP;clear - U F;lia).
 assert (RP:(0<r)%nat) by (clear - R F;lia).
 unfold r. rewrite (merge_four ka (i10K ka a) 3 (realGap n a v g) K RP).
 assert (BP:(0<realGap n a v g)%nat) by (clear - B F;lia).
 unfold realGap. fold ka. rewrite (placed_four ka (i8K ka a) 0 (returnCount n a v g) K BP).
 pose proof (count_four n nn a v g h H) as T. fold ka in T. clear - T. lia.
Qed.
