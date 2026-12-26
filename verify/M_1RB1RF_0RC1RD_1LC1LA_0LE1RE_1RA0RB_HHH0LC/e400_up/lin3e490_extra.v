From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e480_prices lin3e134_tok lin3e484_both lin3e484_pre lin3e486_front lin3e486_cross lin3s3_ret lin3e13_turn lin3e486_align.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition after_train_in ka i l k r :=
 lin3w_wipe.CHr (ls (two_in ka i l) (btoks (kept_at ka i))) [2;k+2] [Tp] r.
Theorem extra_token ka i l k r :
 6<=ka -> 8<=i -> i+2<=2*ka ->
 let Y:=Z.to_N (tokJ ka i 2) in
 after_train_in ka i l k r -[tm]->+
 before_child ka (i+2) l ([S0]^^(N.to_nat (Y-2)) *> mk6 *> [S0]^^k *> mk6 *> r).
Proof.
 intros K I J Y. set (X:=Z.to_N (amount ka i)).
 pose proof (proj1 (amount_full ka i K J)) as A.
 pose proof (proj1 (early_price ka i 2 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as C.
 pose proof (capK_big ka ltac:(lia)) as D.
 assert (B:Forall (fun x=>(2<=x)%N) [X;Y;N.of_nat (k+2)]) by (unfold X,Y;repeat constructor;lia).
 pose proof (e13_trail [] X [Y;N.of_nat (k+2)] [Tp] r (Forall_nil _) eq_refl B) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 change (rs (tl0 (lin3w_episodes.fw [2;N.to_nat (N.of_nat (k+2));2;N.to_nat Y;2;N.to_nat X] [Tp])) r=
   [S0]^^(Z.to_nat (amount ka i)-2) *> mk6 *> [S0]^^(N.to_nat (Y-2)) *> mk6 *>
   [S0]^^(N.to_nat (N.of_nat (k+2)-2)) *> mk6 *> r) in L.
 rewrite Nat2N.id in L. replace (N.to_nat (N.of_nat (k+2)-2)) with k in L by lia.
 pose proof (wipe_next ka i l _ K J [2;k+2;2;N.to_nat Y;2;N.to_nat X] [Tp] r
   ltac:(unfold X,Y;repeat constructor;lia) eq_refl L) as Run.
 unfold lin3w_wipe.CHr in Run.
 change [2;k+2;2;N.to_nat Y;2;N.to_nat X] with ([2;k+2]++[2;N.to_nat Y;2;N.to_nat X]) in Run.
 rewrite ls_app3 in Run. exact Run.
Qed.
