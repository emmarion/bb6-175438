From L3 Require lin3e107_cfold lin3e123_chk lin3e123_tg lin3e196_train lin3e453_spec lin3e455_op lin3e456_fit lin3e83_law lin3e93_sweep.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e196_train lin3e453_spec lin3e83_law lin3e123_tg lin3e123_chk lin3e455_op lin3e456_fit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition unit6 := OAb [DBt 0 62801] 1 125601 125602.
Definition after6 r : cst :=
 (if Nat.eqb r 1 then KE else KV,1,1,
  if Nat.eqb r 1 then 157009%N else 157010%N,
  if Nat.ltb r 2 then 999999992%Z else 999999994%Z).
Lemma first_test r : r<4 -> cobj (start6 r) unit6=Some (after6 r).
Proof.
 destruct r as [|[|[|[|r]]]];intro H;[ | | | |lia];vm_compute;reflexivity.
Qed.
Theorem first_unit b g : (3*Z.of_nat g=14-tokJ 6 7844 2)%Z ->
 exists s, fitsT s (toT (after6 (residue 3 b))) /\
 StepOKC (sweptC 3 b) (last_side 6 g) (olen1 (lastA 6 g)) s.
Proof.
 intro H. pose proof (first_test _ (small_res 3 b)) as C.
 destruct (Tobj_ok _ _ _ (cobj_ok _ _ _ C I) _ _ (actual_class g H) (initial6 b)) as (s & R & F).
 exists s. split;[exact F|].
 intros W G Rep0 l n r. rewrite as_A.
 exact (vobjXC_ok _ _ _ R W G Rep0 l n r).
Qed.
Local Opaque lin3e91_chain.Fb1R residue after6 tokJ sweptC dead lastA last_side budget.
