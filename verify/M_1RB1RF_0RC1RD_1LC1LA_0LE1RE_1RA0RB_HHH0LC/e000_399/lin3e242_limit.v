From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e98_frz0.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e213_train lin3e216_room lin3e240_guard lin3e214_end lin3e240_finish lin3e240_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ending4 q p I := (16*trainValue4 q p I+16)%Z.
Definition finalSize q p := 2+(p+q).
Local Open Scope Z_scope.
Lemma ending_bounds q p I : scales4 q p -> within4 q I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof.
 intros S0a M e.
 destruct (train_bounds q p I S0a M) as (_ & L & U).
 pose proof (scale_square (p+q) ltac:(destruct S0a;lia)).
 assert (E:p4 e=16*p4 (p+q)).
 { change (p4 (S (S (p+q)))=16*p4 (p+q)). rewrite !fourS. lia. }
 assert (T:Z.of_nat e=Z.of_nat (p+q)+2) by (unfold e,finalSize;lia).
 unfold ending4. nia.
Qed.
Lemma far4 q p I g :
 let e:=finalSize q p in let V:=ending4 q p I-Z.of_nat (g-Nfz p) in
 scales4 q p -> within4 q I -> 32*p4 e<=Z.of_nat g ->
 (Nfz p<=g /\ 12*e<=g-Nfz p)%nat /\ 16*p4 e<=gdead e V.
Proof.
 intros e V H M G.
 pose proof (proj2 (ending_bounds _ _ _ H M)) as U. fold e in U.
 pose proof (rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 unfold gdead,V. rewrite fourS. lia.
Qed.
