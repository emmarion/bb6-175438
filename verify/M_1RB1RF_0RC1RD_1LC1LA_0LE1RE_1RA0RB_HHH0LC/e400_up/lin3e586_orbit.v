From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e15_ucls lin3e267_class lin3e38_lvl lin3e20_zone lin3e566_law lin3e572_depth lin3e579_capital lin3e583_depth lin3e566_weight lin3e584_row lin3e584_cash lin3e586_gain.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Record account := accountOf { sizeR : nat; scaleR : Z; offsetR : Z; totalR : Z }.
Definition advanceRow a :=
 let p:=sizeR a in let l:=scaleR a in
 accountOf (Pnx p) (lamNext l) (kapLv l (offsetR a) p)
    (childWeight p l (totalR a)).
Definition firstAccount k :=
 accountOf (PL k 4) (lamT 3) (kapT k 3) (childWeight (PL k 3) (lamT 2) (thirdBase k)).
Definition accountAt k z := Nat.iter z advanceRow (firstAccount k).
Definition fitsAccount a := withinPrices (sizeR a) (scaleR a) (offsetR a) (totalR a).
Definition represents a f :=
 sizeR a=dP (desc f) /\ scaleR a=dlam (desc f) /\ offsetR a=dkap (desc f) /\ totalR a=cash f.
Lemma advance_rep a f g I :
 represents a f -> routeLink I f g -> (1<=limit g)%nat -> represents (advanceRow a) g.
Proof.
 intros (P & L & C & E) T U.
 pose proof (route_cash I f g T U) as V. destruct T as ((B & Y & H) & _).
 unfold represents,advanceRow. cbn [sizeR scaleR offsetR totalR].
 rewrite P,L,C,E,B,Y,H,V. repeat split;reflexivity.
Qed.
Lemma profile_low k z :
 dlo (profile k z)=9*Z.of_nat (dP (profile k z))+111.
Proof.
 unfold profile. cbv beta iota zeta delta [descriptor dlo dP].
 unfold RloG. assert (E:ub (rowClass z)=3%N) by (destruct z;reflexivity).
 rewrite E. lia.
Qed.
