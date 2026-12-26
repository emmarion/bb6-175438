From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e9_inv lin3e484_both lin3e484_pre lin3e13_turn lin3e212_merge lin3e486_front lin3e494_range lin3e494_front.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem extra_wipe ka i t l G r Y : 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> (2<=Y)%N ->
 walkS (two_in ka i l) (Y::stripe ka i t) (G+2) r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r)).
Proof.
 intros K [I J] B. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 assert (V:Forall (fun x=>(2<=x)%N) ((X::xs)++[Y])).
 { apply Forall_app. split;[exact D|constructor;[exact B|constructor]]. }
 replace (Y::stripe ka i t) with (rev ((X::xs)++[Y])) by (rewrite rev_app_distr;reflexivity).
 rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 apply (proj2 (strip_start ka i K J) l _ (btoks (rev ((X::xs)++[Y]))) (repeat Tp (S (N.to_nat G))) r
   (btoks_ge2 _ (Forall_rev V)) eq_refl).
 pose proof (e13_trail [] X (xs++[Y]) (repeat Tp (S (N.to_nat G))) r (Forall_nil _) eq_refl V) as L.
 change (lin3w_episodes.fw [] ?w) with w in L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite rs_tl0_rep in L.
 change ([S1]^^6) with mk6 in L. rewrite trail_strip,trail_join in L. exact L.
Qed.
