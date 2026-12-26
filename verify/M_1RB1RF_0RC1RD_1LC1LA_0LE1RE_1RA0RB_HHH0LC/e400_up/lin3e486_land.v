From L3 Require lin3e134_tok.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e92_crossz lin3e92_inv lin3e486_res lin3e486_accept lin3e480_prices.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma rem_amount3 ka i : (6<=ka)%nat -> (4<=i<=2*ka)%nat ->
 KR (PK ka)+6-3*remT ka i 3=tokJ ka i 3 /\ RangeZ (PK ka) (remT ka i 3).
Proof.
 intros K I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i 3) by (unfold expOK;lia).
 pose proof (tok_div3 ka H i 3 ltac:(lia) E).
 split;[lia|]. apply (rem_range ka H _ (tokJ ka i 3));[lia| |].
 - exact (proj1 (early_price ka i 3 K ltac:(lia) (proj2 I) E)).
 - exact (tok_ub ka H i 3 ltac:(lia) E).
Qed.
Local Open Scope nat_scope.
Theorem early_landing3 ka i :
 10<=ka -> 10<=i -> 2*i<=ka+10 ->
 LandP (PK ka) (Z.to_N (remT ka i 3)).
Proof.
 intros K I B. set (m:=i-5). set (d:=ka-2*m).
 assert (D:d+2*m=ka) by (unfold d,m;lia).
 pose proof (digit_match3 ka d m K ltac:(unfold m;lia) D) as R.
 cbv zeta in R. replace (m+5) with i in R by (unfold m;lia).
 pose proof (proj2 (rem_amount3 ka i ltac:(lia) ltac:(lia))) as T.
 assert (V:(0<=remT ka i 3)%Z) by (destruct T;lia).
 apply (Wok_land _ _ _ _ (prefix_accept3 ka d m K D)).
 - rewrite Z2N.id by exact V. exact R.
 - rewrite Z2N.id by exact V. exact T.
Qed.
Theorem landing_both3 ka i :
 10<=ka -> 10<=i<=2*ka ->
 LandP (PK ka) (Z.to_N (remT ka i 3)).
Proof.
 intros K [L U]. destruct (le_dec (2*i) (ka+10)) as [B|B].
 - exact (early_landing3 _ _ K L B).
 - assert (V:valOK ka i 3).
   { unfold valOK,hS. destruct (Nat.odd ka) eqn:O;[lia|].
     assert (A:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
     apply Nat.even_spec in A. destruct A. lia. }
   pose proof (proj1 (rem_amount3 ka i ltac:(lia) ltac:(lia))) as R.
   pose proof (proj1 (lin3e480_prices.early_price ka i 3 ltac:(lia) ltac:(lia) U
      ltac:(unfold lin3e134_tok.expZ;lia))) as C.
   exact (proj2 (land_tok ka ltac:(lia) i 3 _ ltac:(lia) V C R)).
Qed.
