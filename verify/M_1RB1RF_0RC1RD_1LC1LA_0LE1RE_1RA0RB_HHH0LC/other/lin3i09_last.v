From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e697_mass lin3e659_bound lin3e699_pin lin3e715_top lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e669_origin lin3e9_unit lin3e715_compare lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3f18_marker.
Lemma two_cap X Y R t V :
 0<X -> 0<=R -> 0<t ->
 5*(Y*(lam2*lam2*t))<X ->
 V*X<=3*2^106*Y*R -> 5*(lam2*lam2)*(t*V)<=3*2^106*R.
Proof.
 intros P Q T A B.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 assert (L:0<=5*(lam2*lam2)*t) by (unfold lam2;lia).
 replace (5*(lam2*lam2)*(t*V)*X) with (5*(lam2*lam2)*t*(V*X)) by ring.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ L B) _).
 replace (5*(lam2*lam2)*t*(3*2^106*Y*R)) with (3*2^106*R*(5*(Y*(lam2*lam2*t)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[lia|lia].
Qed.
Theorem two_bracket k q :
 (7<=k)%nat -> 5*measured k q<2^pK k ->
 gainAt lam2 q 0*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K H. pose proof (limit_floor k K) as D.
 assert (P:0<base_power k) by (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (R:0<=root_power k) by (unfold root_power;apply Z.pow_nonneg;lia).
 assert (T:0<lam2^Z.of_nat q) by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold measured in H.
 replace (Z.of_nat (q+2)) with (Z.of_nat q+2) in H by lia.
 rewrite Z.pow_add_r in H by lia.
 replace (lam2^2) with (lam2*lam2) in H by ring.
 replace (lam2^Z.of_nat q*(lam2*lam2)) with (lam2*lam2*lam2^Z.of_nat q) in H by ring.
 pose proof (two_cap _ _ _ _ _ P R T H (start_ceiling k ltac:(lia))) as B.
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 generalize dependent (lam2^Z.of_nat q*startMass k). intros x B.
 generalize dependent (vL lam2 (kap2K k) (AP (upperP k))). intros y D.
 generalize dependent (root_power k). intros w R B D.
 clear - R B D. unfold lam2 in *. lia.
Qed.
Local Open Scope nat_scope.
Theorem two_marker k q :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lastTurn k=q -> (5*measured k q<2^pK k)%Z -> 0<wideMarker d r q.
Proof.
 intros d r K E H.
 pose proof (proj1 (turn_spec k K)) as T. rewrite E in T.
 pose proof (room_past k _ K (root_date k K)) as Rm.
 destruct (bottom_ready k K) as [V A].
 pose proof (two_bracket k q K H) as B. rewrite initial_eq in B.
 exact (zero_under d r q V A ltac:(lia) B).
Qed.
