From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3d27_death.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e9_inv lin3e484_both lin3e484_pre lin3e13_turn lin3e486_front lin3e494_range lin3e494_front lin3e227_above lin3e205_turn.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem saved_wipe ka i t l y r Y : 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> (2<=Y)%N ->
 3<=y ->
 underToken (two_in ka i l) (stripe ka i t) Y y r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (savedRear y r)).
Proof.
 intros K [I J] B Size. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 assert (V:Forall (fun x=>(2<=x)%N) ((X::xs)++[Y])).
 { apply Forall_app. split;[exact D|constructor;[exact B|constructor]]. }
 unfold underToken. rewrite !lin3d27_death.CHr_ls.
 change (lin3w_wipe.CHr (two_in ka i l) ([2;y]++btoks (Y::stripe ka i t)) [Tp] r -[tm]->+ before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (savedRear y r))).
 replace (Y::stripe ka i t) with (rev ((X::xs)++[Y])) by (rewrite rev_app_distr;reflexivity).
 assert (D0:Forall (le 2) [2;y]) by (repeat constructor;lia).
 apply (proj2 (strip_start ka i K J) l _ ([2;y]++btoks (rev ((X::xs)++[Y]))) [Tp] r
   (proj2 (Forall_app _ _ _) (conj D0 (btoks_ge2 _ (Forall_rev V)))) eq_refl).
 pose proof (e13_trail [2;y] X (xs++[Y]) [Tp] r D0 eq_refl V) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite lin3e205_turn.peel in L by exact Size.
 change ([S1]^^6) with mk6 in L.
 replace (y-2) with (N.to_nat (N.of_nat (y-2))) in L by lia.
 rewrite trail_strip,trail_join,Nat2N.id in L. exact L.
Qed.
