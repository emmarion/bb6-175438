From L3 Require lin3e283_age lin3e287_test lin3e288_class lin3e288_lifts lin3e288_row lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e288_lifts lin3e288_class lin3e287_test lin3e288_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition uniform n (D:nat->ldat) :=
 forall i,i<n -> regular (D i) /\ gates (D i).
Fixpoint checks_at n (D:nat->ldat) z Q r v {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>open_row d (D 1) r v
 | S k=>endpoints d (4^S k) r (start_fields d z Q r) /\
         checks_at k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) v
 end.
Lemma both_tests (A B C D:Prop) :
 (A <-> B) -> (C <-> D) -> (A /\ C <-> B /\ D).
Proof. tauto. Qed.
Local Opaque endpoints lin3e287_limit.prices lin3e259_origin.incoming lin3e259_origin.recover lin3e257_budget.betweenD lin3e258_scale.fixedClass regular gates.
