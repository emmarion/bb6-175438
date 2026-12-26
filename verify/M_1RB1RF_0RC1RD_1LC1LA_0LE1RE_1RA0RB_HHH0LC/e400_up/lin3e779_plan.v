From L3 Require lin3e578_four lin3e584_plan lin3e584_row lin3e599_lift lin3e686_chain lin3e763_chain lin3e779_lift.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e686_chain lin3e599_lift lin3e578_four.
Local Open Scope nat_scope.
Local Opaque lin3e687_row.dbAt lin3e614_tower.duration.
From L3 Require Import lin3e779_lift lin3e763_chain lin3e599_lift.
Import ListNotations.
Local Open Scope nat_scope.
Definition askOne z := Nat.iter (S (S z)) parentDate 0.
Lemma parents_eq k x y z :
 parents (prependRows k x (fundedPlan k y)) (S (S z))=leaders k z.
Proof.
 induction z as [|z IH];[reflexivity|].
 change (parents (prependRows k x (fundedPlan k y)) (S (S z))++[(profile k z,amount k z)]
        =leaders k z++[(profile k z,amount k z)]).
 now rewrite IH.
Qed.
