From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e134_tok lin3e484_both lin3e484_pre lin3e13_turn lin3e212_merge lin3e486_front lin3e494_range lin3e492_prices.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition each ka i t := List.map (fun j=>Z.to_N (tokJ ka i j)) (seq 2 t).
Definition stripe ka i t := rev (Z.to_N (amount ka i)::each ka i t).
Fixpoint trail (xs:list N) G r :=
 match xs with
 | []=>[S0]^^(N.to_nat G) *> r
 | x::ys=>[S0]^^(N.to_nat (x-2)) *> mk6 *> trail ys G r
 end.
Lemma extend_list ka i t :
 each ka i (S t)=each ka i t++[Z.to_N (tokJ ka i (2+t))].
Proof. unfold each. rewrite seq_S,map_app. reflexivity. Qed.
Lemma extend_stripe ka i t :
 stripe ka i (S t)=Z.to_N (tokJ ka i (2+t))::stripe ka i t.
Proof.
 unfold stripe. rewrite extend_list. cbn [rev]. rewrite rev_app_distr. reflexivity.
Qed.
Lemma trail_join xs x G r :
 trail (xs++[x]) G r=trail xs (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r).
Proof. induction xs as [|a xs IH];[reflexivity|]. cbn [app trail]. rewrite IH. reflexivity. Qed.
Lemma trail_strip xs G r :
 trailR (List.map (fun X=>(X-2)%N) xs) (mk6 *> [S0]^^(N.to_nat G) *> r)=
 mk6 *> trail xs G r.
Proof. induction xs as [|a xs IH];[reflexivity|]. cbn [List.map trailR trail]. rewrite IH. reflexivity. Qed.
Lemma old_token ka i j : 6<=ka -> 2<=j -> 2*j+5<=i<=12*ka ->
 let x:=Z.to_N (tokJ ka i j) in (4098<=x)%N /\ Z.of_N x=tokJ ka i j.
Proof.
 intros K J I x. pose proof (proj1 (linear_price ka i j K J ltac:(lia)
   ltac:(unfold expZ;lia))).
 pose proof (capK_big ka ltac:(lia)). unfold x. lia.
Qed.
Theorem stripe_wipe ka i t l G r : 6<=ka -> 2*(2+t)+5<=i+2<=12*ka ->
 walkS (two_in ka i l) (stripe ka i t) (G+2) r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) G r).
Proof.
 intros K [I J]. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 apply (proj2 (strip_start ka i K J) l _ (btoks (rev (X::xs))) (repeat Tp (S (N.to_nat G))) r
   (btoks_ge2 _ (Forall_rev D)) eq_refl).
 pose proof (e13_trail [] X xs (repeat Tp (S (N.to_nat G))) r (Forall_nil _) eq_refl D) as L.
 change (lin3w_episodes.fw [] ?w) with w in L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite rs_tl0_rep in L.
 change ([S1]^^6) with mk6 in L. rewrite trail_strip in L. exact L.
Qed.
