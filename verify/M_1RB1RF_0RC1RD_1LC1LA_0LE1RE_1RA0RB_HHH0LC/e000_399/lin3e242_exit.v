From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e98_frz0.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e240_guard lin3m2_ahalf lin3e240_pass lin3e242_limit lin3e242_fall lin3e82_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition output4 q p D B g l tail dst :=
 let e:=finalSize q p in
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 dst=exit4 e l y b tail.
Theorem through4 q p D B g l tail :
 scales4 q p -> (32*p4 (finalSize q p)<=Z.of_nat g)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> tail) -[tm]->+ dst /\
 output4 q p D B g l tail dst.
Proof.
 intros H G Band R.
 pose proof (wake_band q D ltac:(destruct H;lia) (proj1 Band) (proj2 Band)) as M.
 pose proof (proj1 (proj1 (far4 _ _ _ g H M G))) as E.
 destruct (pass4 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail)
    H (le_n _) Band R) as (c & A & Y).
 rewrite <-zsplit in A. replace (Nfz p+(g-Nfz p)) with g in A by lia.
 destruct (finish4 q p D B g l tail c H M G Y) as (y & b & L & U & Walk).
 eexists. split;[exact (evstep_progress_trans _ _ _ _ A Walk)|].
 exists y,b. exact (conj L (conj U eq_refl)).
Qed.
