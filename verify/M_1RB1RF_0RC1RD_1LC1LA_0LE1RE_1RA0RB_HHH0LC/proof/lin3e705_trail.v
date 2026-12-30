From L3 Require Import e134_to_i06_rear e478_to_f03_fits e83_to_e105_model.
From Coq Require Import Arith List Lia ZArith.
From L3 Require lin3e108_l1s lin3e478_seed.
Import lin3e83_law lin3e108_l1s lin3e134_fast lin3e478_ratio lin3e478_seed lin3e478_moves.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem last_count k y a v n : 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 trlN n (plan k y v)=a+1.
Proof.
 intros A B. revert n. induction v as [|v IH]; intro n; rewrite (lin3f01_tight.plan_cons _ _ _ _ A B).
 - reflexivity.
 - apply IH.
Qed.
