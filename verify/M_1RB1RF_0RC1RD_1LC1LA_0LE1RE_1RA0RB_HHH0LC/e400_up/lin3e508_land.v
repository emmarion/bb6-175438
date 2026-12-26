From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e503_price lin3e92_crossz lin3e92_inv lin3e493_land lin3e506_land lin3e508_bound lin3e508_sparse lin3e508_size lin3e508_value.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma priceY ka i j m y :
 (20<=ka)%nat -> (2<=j<=m)%nat -> (i=m+2*j)%nat ->
 (8<=m)%nat -> (2*m<=ka)%nat -> Z.of_N y=AP (PK ka)+1-remT ka i j ->
 Z.of_N y mod 4=0 /\ part y 1=0%N /\ solvent y 1 3 (PK ka-1).
Proof.
 intros K J I M T Y.
 destruct (residue_total ka i j m y K (proj1 J) I M T Y) as [X R].
 destruct (residue_floor y (keep15 y 2 (2*m) (-32) ltac:(lia) X)) as [B C].
 split;[exact B|]. split;[exact C|].
 destruct (factor_fits ka m j J) as (A & D & E & F).
 exact (sparse_credit y (2*m) ka (8*m+12) (87*factorY m j-32) (30*factorY m j+320)
   (PK ka-1) ltac:(lia) ltac:(lia) (shift_bound m M)
   (full_bound ka (8*m+12) ltac:(lia) ltac:(lia)) A D E F X R).
Qed.
Theorem uniform_lower ka i j :
 (20<=ka)%nat -> (2<=j)%nat -> (2*j+8<=i<=12*ka)%nat -> (3*j<=i)%nat ->
 lowerLand (PK ka) (Z.to_N (remT ka i j)).
Proof.
 intros K J I L. destruct (early_data ka i j ltac:(lia) J ltac:(lia)) as (E & R & C & B).
 destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 2:{ apply (proj1 (lower_iff (PK ka) (Z.to_N (remT ka i j)) ltac:(unfold PK;lia))).
     exact (proj2 (land_tok ka ltac:(lia) i j _ J
       (valOKh_valOK ka ltac:(lia) i j (enough_exponent ka i j J ltac:(lia))) C E)). }
 set (m:=(i-2*j)%nat) in *.
 assert (A:(i=m+2*j)%nat) by (unfold m;lia).
 pose proof (low_ident ka i j m K J A ltac:(lia)) as G.
 set (r:=remT ka i j) in *. set (P:=PK ka) in *.
 destruct R as [R U]. assert (T:0<=r) by lia.
 assert (V:Y1 P (Z.to_N r)=AP P+1-r).
 { unfold Y1. rewrite N2Z.inj_div,Z2N.id by exact T. change (Z.of_N 4) with 4.
   rewrite Z.mod_eq in G by lia. lia. }
 set (y:=Z.to_N (Y1 P (Z.to_N r))).
 assert (W:Z.of_N y=AP P+1-r) by (unfold y;rewrite Z2N.id by lia;exact V).
 destruct (priceY ka i j m y K ltac:(lia) A ltac:(lia) ltac:(lia) W) as (X & F & S).
 unfold lowerLand. cbv zeta. fold y. rewrite F.
 split;[apply N2Z.inj;rewrite N2Z.inj_mod,Z2N.id by exact T;exact G|].
 split;[apply N2Z.inj_le;rewrite Z2N.id by exact T;exact R|].
 split;[lia|]. split;[rewrite V,<-W;exact X|].
 split;[left;reflexivity|exact S].
Qed.
