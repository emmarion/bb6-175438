From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e41_tow lin3e573_order lin3e570_row lin3e555_order.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ceiling P := (4^Z.of_nat P-(12*Z.of_nat P+16))/4.
Definition withinPrices P l c V m :=
 vL l c (9*Z.of_nat P+111)<=V /\
 lamNext l^Z.of_nat (m+2)*V<vL l c (ceiling P+1).
Lemma gain_terminal l m :
 gainAt l (maxAge m) (maxAge m/2)=lamNext l^Z.of_nat (m+2).
Proof.
 assert (A:(maxAge m/2=2*(m+2))%nat).
 { unfold maxAge. symmetry;apply (Nat.div_unique _ _ _ 0);lia. }
 unfold gainAt,lamNext. rewrite A.
 replace (maxAge m-2*(m+2))%nat with (2*(m+2))%nat by (unfold maxAge;lia).
 rewrite <-Z.pow_mul_r,Nat2Z.inj_mul by lia.
 change (Z.of_nat 2) with 2. rewrite Z.pow_mul_l. ring.
Qed.
Lemma price_order l c x y :
 2<=l -> (x<=y <-> vL l c x<=vL l c y).
Proof.
 intro H. unfold vL. rewrite <-Z.add_le_mono_r,<-Z.mul_le_mono_pos_l by lia. reflexivity.
Qed.
Lemma price_strict l c x y :
 2<=l -> (x<=y <-> vL l c x<vL l c (y+1)).
Proof.
 intro H. unfold vL. rewrite <-Z.add_lt_mono_r,<-Z.mul_lt_mono_pos_l by lia. lia.
Qed.
Theorem scalar_prices d r m :
 LvD d -> dlo d=9*Z.of_nat (dP d)+111 -> dM d=ceiling (dP d) ->
 (priceRange d r m <-> withinPrices (dP d) (dlam d) (dkap d) (capital d r) m).
Proof.
 intros D E H. pose proof (proj1 (proj2 D)) as L.
 unfold priceRange,withinPrices. rewrite E,H,(price_order _ (dkap d) _ _ L),(price_strict _ (dkap d) (rowPrice d r (maxAge m)) _ L).
 pose proof (mass_mark d r (maxAge m) (maxAge m/2) D
    ltac:(pose proof (Nat.Div0.mul_div_le (maxAge m) 2);lia)) as A.
 rewrite gain_terminal in A. rewrite <-A. reflexivity.
Qed.
