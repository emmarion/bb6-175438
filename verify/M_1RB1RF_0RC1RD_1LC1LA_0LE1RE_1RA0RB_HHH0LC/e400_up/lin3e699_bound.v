From L3 Require lin3e27_geo lin3e35_kap lin3e547_amount lin3e548_count lin3e653_find lin3e696_room lin3e699_guard lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e547_amount lin3e548_count lin3e653_find lin3e696_room.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K lin3e137_cnt.cntA lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
Lemma charge_band k q :
 2^(35*Z.of_nat (q+2))<=charge k q<=2^(36+(2*Z.of_nat k+98)+36*Z.of_nat (q+2)).
Proof.
 destruct (firstY k) as [A B].
 assert (U:1<=Yq k 20 5).
 { refine (Z.le_trans _ _ _ _ A). apply (Z.pow_le_mono_r 2 0);lia. }
 assert (L:2^35<=lam2<=2^36) by (unfold lam2;lia).
 assert (V:0<=lam2^Z.of_nat (q+2)) by (apply Z.pow_nonneg;lia).
 unfold charge. rewrite (Z.pow_add_r 2 (36+_)),(Z.pow_add_r 2 36), (Z.pow_mul_r 2 35), (Z.pow_mul_r 2 36) by lia.
 split.
 - transitivity (lam2^Z.of_nat (q+2));[apply Z.pow_le_mono_l;lia|nia].
 - rewrite <- (Z.mul_assoc (2^36)). apply Z.mul_le_mono_nonneg;try lia.
   + apply Z.mul_le_mono_nonneg;try lia. apply Z.pow_le_mono_l;lia.
Qed.
Local Transparent pK lastRoom.
Lemma charge_early k q :
 (7<=k)%nat -> (q<=lastRoom k)%nat -> turnsOK k q=true.
Proof.
 intros K L. unfold turnsOK. apply Z.ltb_lt.
 refine (Z.le_lt_trans _ _ _ (proj2 (charge_band k q)) _).
 apply Z.pow_lt_mono_r;[lia|unfold pK;lia|].
 pose proof (psize k ltac:(lia)). unfold pK in *. unfold lastRoom in L.
 pose proof (Nat.Div0.mul_div_le (P0K k-(257+2*k)) 36). lia.
Qed.
Lemma charge_late k q :
 turnsOK k q=true -> (35*(q+2)<P0K k)%nat.
Proof.
 unfold turnsOK,pK. rewrite Z.ltb_lt. intro H.
 pose proof (Z.le_lt_trans _ _ _ (proj1 (charge_band k q)) H) as L.
 apply Z.pow_lt_mono_r_iff in L;lia.
Qed.
Local Transparent lastTurn.
Theorem turn_spec k :
 (7<=k)%nat ->
 (lastRoom k<lastTurn k)%nat /\ turnsOK k (lastTurn k)=false /\
 forall q,(q<lastTurn k)%nat -> turnsOK k q=true.
Proof.
 intro K. destruct (boundary_spec (turnsOK k) (P0K k)) as (L & E & B).
 fold (lastTurn k) in *.
 assert (H:turnsOK k (lastTurn k)=false).
 { destruct E as [E|E];[|exact E]. destruct (turnsOK k (lastTurn k)) eqn:A;[|reflexivity].
   pose proof (charge_late k _ A). lia. }
 split;[|exact (conj H B)].
 destruct (le_dec (lastTurn k) (lastRoom k)) as [T|T];[rewrite (charge_early _ _ K T) in H;discriminate|lia].
Qed.
