From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_episodes lin3e16_res lin3e35_kap lin3e78_old.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e484_both lin3e484_pre lin3e9_unit lin3e486_align lin3e486_land lin3e13_turn lin3e212_merge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition two_in ka i l :=
 resN l [lin3e78_old.chk ka (i+2);lin3e78_old.chk ka (S (i+2))].
Theorem front_two ka i l Y k r :
 6<=ka -> i+2<=2*ka -> (2<=Y)%N ->
 walkS (two_in ka i l) [Y;Z.to_N (amount ka i)] (N.of_nat (k+2)) r -[tm]->+
 before_child ka (i+2) l ([S0]^^(N.to_nat (Y-2)) *> mk6 *> [S0]^^k *> r).
Proof.
 intros K J B. set (X:=Z.to_N (amount ka i)).
 pose proof (proj1 (amount_full ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) [X;Y]) by (unfold X;repeat constructor;lia).
 rewrite (walkS_chr _ _ (N.of_nat (k+2)) _ k ltac:(lia)).
 apply (wipe_next ka i l _ K J [2;N.to_nat Y;2;N.to_nat X] (repeat Tp (S k)) r ltac:(unfold X;repeat constructor;lia) eq_refl).
 pose proof (e13_trail [] X [Y] (repeat Tp (S k)) r (Forall_nil _) eq_refl D) as L.
 change (lin3w_episodes.fw [] ?w) with w in L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite rs_tl0_rep in L. exact L.
Qed.
Lemma third_gap ka i : 6<=ka -> 8<=i -> i+2<=2*ka ->
 (remT ka (i+2) 3=tokJ ka i 2-6+4*remT ka (i+2) 2-KR (PK ka))%Z.
Proof.
 intros K I J.
 pose proof (proj1 (rem_amount ka (i+2) K ltac:(lia))) as E.
 pose proof (proj1 (rem_amount3 ka (i+2) K ltac:(lia))) as F.
 pose proof (trail_law ka (i+2) _ 1 2 _ (le_n 2) ltac:(lia) E) as T.
 replace (i+2-2) with i in T by lia.
 apply (f_equal (fun l=>nth 1 l 0%Z)) in T.
 change (KR (PK ka)+6-3*(tokJ ka i 2-6+4*remT ka (i+2) 2-KR (PK ka))=tokJ ka (i+2) 3)%Z in T.
 lia.
Qed.
