(* The amount that the root is due at each date, and its mass in the opening. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require mass_growth pair_three row_price_bounds row_price_level root_date_index.
From L3 Require Import token_balance.

Import mass_growth row_price_bounds row_price_level.
Local Open Scope Z_scope.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
(* A later date with at most two markers less for each date has at least the same gain: a marked factor is at least
   a plain one, and two marked factors are less than three plain ones. *)
Lemma gain_order l u j v m :
 16<=l -> (j<=u)%nat -> (u<=v)%nat -> (j<=m+2*(v-u))%nat -> gainAt l u j<=gainAt l v m.
Proof.
 intros L J U D. unfold gainAt. assert (W:l<=muL l<=4*l) by (unfold muL;lia).
 assert (P0:forall a n,0<=a -> 0<=a^Z.of_nat n) by (intros;apply Z.pow_nonneg;assumption).
 destruct (le_lt_dec j m) as [A|A].
 - replace (Z.of_nat m) with (Z.of_nat j+Z.of_nat (m-j)) by lia. rewrite Z.pow_add_r,<-Z.mul_assoc by lia. apply Z.mul_le_mono_nonneg_l;[apply P0;lia|].
   transitivity (l^Z.of_nat (m-j)*l^Z.of_nat (v-m)).
   + rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
   + apply Z.mul_le_mono_nonneg_r;[apply P0;lia|apply Z.pow_le_mono_l;lia].
 - set (n:=(j-m)%nat). replace (Z.of_nat j) with (Z.of_nat m+Z.of_nat n) by lia. replace (Z.of_nat (v-m)) with (Z.of_nat n+Z.of_nat (v-u)+Z.of_nat (u-j)) by lia.
   rewrite !Z.pow_add_r,<-!Z.mul_assoc by lia. apply Z.mul_le_mono_nonneg_l;[apply P0;lia|]. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply P0;lia|].
   transitivity ((4*l)^Z.of_nat n);[apply Z.pow_le_mono_l;lia|]. rewrite Z.pow_mul_l,Z.mul_comm. apply Z.mul_le_mono_nonneg_l;[apply P0;lia|].
   transitivity (4^(2*Z.of_nat (v-u)));[apply Z.pow_le_mono_r;lia|]. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia.
Qed.
(* At most every second visit has the larger multiplier 4l-3, so 3l a visit covers both. *)
Lemma gain_rate l h : 2<=l -> gainAt l h (h/2)<=(3*l)^Z.of_nat h.
Proof.
 intro L. set (m:=(h/2)%nat). pose proof (Nat.Div0.mul_div_le h 2 : (2*m<=h)%nat) as M.
 unfold gainAt. rewrite Z.mul_comm. replace (Z.of_nat (h-m)) with (Z.of_nat (h-2*m)+Z.of_nat m) by lia. replace (Z.of_nat h) with (Z.of_nat (h-2*m)+2*Z.of_nat m) by lia.
 rewrite !Z.pow_add_r,Z.pow_mul_r,<-Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia|apply Z.pow_nonneg;unfold muL;nia|apply Z.pow_le_mono_l;unfold muL;nia].
Qed.
Local Open Scope nat_scope.
Local Opaque kap2K.
(* The gain of the price at the date Q, the same for either origin. *)
Notation increase Q := (gainAt lam2 Q (Q/2)).
(* The amount of the root at its opening, the date 0 of its row, and its mass. *)
Definition before (o:bool) k := token_balance.balanceAt k (12-3*pair_three.origin o) (1-pair_three.origin o).
Definition startMass o k := vL lam2 (kap2K k) (before o k).
Definition limitMass ka := vL lam2 (kap2K ka) (M2K ka).
