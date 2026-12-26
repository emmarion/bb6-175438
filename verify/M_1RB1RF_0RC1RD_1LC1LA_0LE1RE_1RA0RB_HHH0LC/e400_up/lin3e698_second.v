From L3 Require lin3e227_upper lin3e318_three lin3e39_inst lin3e41_tow lin3e437_six lin3e549_normal lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e596_price lin3e653_start lin3e695_turn lin3e697_pair lin3e698_cut lin3e698_pair lin3e698_toll lin3e83_law.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e39_inst lin3e41_tow lin3e83_law lin3e227_upper lin3e549_normal lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_second.basePrice lin3e305_room.row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass pK lam3 lin3e302_pure.factor.
From L3 Require Import lin3e318_three lin3e437_six lin3e554_source lin3e566_law lin3e570_row lin3e596_price lin3e653_start lin3e695_turn lin3e697_pair lin3e698_pair lin3e698_cut lin3e698_toll.
Local Open Scope Z_scope.
Local Opaque horizonX accepts initialUpper.
Lemma toll_over k u :
 (7<=k)%nat ->
 tollL (dP (secondD k))<=rowPrice (secondD k) (initialUpper k) u ->
 ~accepts k u.
Proof.
 intros K T U. destruct (middle_rapid k (k+7) (k+8) 3 ltac:(lia)) as (_ & _ & _ & A & B & _).
 assert (R:rowPrice (secondD k) (initialUpper k) u<=dM (secondD k)).
 { unfold rowPrice. rewrite scale3_here,offset3_here.
   exact (proj2 (regular_prices k u (u/2) ltac:(lia)) U). }
 exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ B (Z.le_trans _ _ _ T (Z.le_trans _ _ _ R A)))).
Qed.
Theorem second_squeeze k u x y :
 (7<=k)%nat -> 0<=x -> 0<=y ->
 4+x+(587+2*Z.of_nat k)<=pK k -> 4+pK k<=y+(568+2*Z.of_nat k) ->
 gainAt lam3 u (u/2)<=2^x -> 2^y<=gainAt lam3 (S u) (S u/2) ->
 horizonX k=S u /\
 forall m,firstTest (secondD k) (initialUpper k) 1 m (horizonX k).
Proof.
 intros K X Y L H A B.
 pose proof (second_toll k (S u) K (second_high k (S u) y K Y H B)) as P.
 pose proof (computed_second k K) as E.
 pose proof (proj1 (E u) (second_low k u x K X L A)) as G.
 assert (U:~(S u<horizonX k)%nat) by (intro T;exact (toll_over k (S u) K P (proj2 (E _) T))).
 assert (J:horizonX k=S u) by lia.
 split;[exact J|]. rewrite J. intros m _. exact P.
Qed.
Theorem second_seven : horizonX 7=840%nat /\
 forall m,firstTest (secondD 7) (initialUpper 7) 1 m (horizonX 7).
Proof.
 refine (second_squeeze 7 839 124983 125130 (le_n _) _ _ _ _ last_low first_high);
  try rewrite scale_seven;vm_compute;discriminate.
Qed.
