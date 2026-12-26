From L3 Require lin3e134_tok lin3e480_prices.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e92_crossz lin3e485_word lin3e485_res lin3e92_inv lin3e484_both.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem early_landing ka i :
 10<=ka -> 8<=i -> 2*i<=ka+6 ->
 LandP (PK ka) (Z.to_N (remT ka i 2)).
Proof.
 intros K I B. set (m:=i-3). set (d:=ka-2*m).
 assert (D:d+2*m=ka) by (unfold d,m;lia).
 pose proof (digit_match ka d m K ltac:(unfold m;lia) D) as R.
 cbv zeta in R. replace (m+3) with i in R by (unfold m;lia).
 pose proof (proj2 (rem_amount ka i ltac:(lia) ltac:(lia))) as T.
 assert (V:(0<=remT ka i 2)%Z) by (destruct T;lia).
 apply (Wok_land _ _ _ _ (prefix_accept ka d m K D)).
 - rewrite Z2N.id by exact V. exact R.
 - rewrite Z2N.id by exact V. exact T.
Qed.
Theorem landing_both ka i :
 10<=ka -> 8<=i<=2*ka ->
 LandP (PK ka) (Z.to_N (remT ka i 2)).
Proof.
 intros K [L U]. destruct (le_dec (2*i) (ka+6)) as [B|B].
 - exact (early_landing _ _ K L B).
 - assert (V:valOK ka i 2).
   { unfold valOK,hS. destruct (Nat.odd ka) eqn:O;[lia|].
     assert (A:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
     apply Nat.even_spec in A. destruct A. lia. }
   pose proof (proj1 (rem_amount ka i ltac:(lia) ltac:(lia))) as R.
   pose proof (proj1 (lin3e480_prices.early_price ka i 2 ltac:(lia) ltac:(lia) U
      ltac:(unfold lin3e134_tok.expZ;lia))) as C.
   exact (proj2 (land_tok ka ltac:(lia) i 2 _ ltac:(lia) V C R)).
Qed.
