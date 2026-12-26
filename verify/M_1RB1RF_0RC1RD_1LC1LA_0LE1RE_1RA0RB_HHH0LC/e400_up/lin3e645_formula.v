From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_law lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e555_order lin3e572_depth lin3e573_order lin3e579_capital lin3e579_speed lin3e584_row lin3e588_cost lin3e591_mark lin3e591_orbit lin3e9_inv lin3e9_unit lin3e591_hit lin3e229_hit lin3e271_full lin3e570_block lin3e570_row lin3e570_slots lin3e573_land lin3e581_range lin3e493_match lin3e644_row lin3e644_coeff.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section VariablePrice.
Variable coefAt : nat -> Z.
Hypothesis coef_ok : forall z, coeff z (coefAt z).
Definition markFactor z u j :=
 gainAt (lamT (S (rowIndex z))) u j*coefAt z.
Lemma center_offset k r a z u j h :
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 exists q,15*(cT k (S (rowIndex z))-valueAt (profile k z) r u j)=
   markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K T J H Z0 L.
 pose proof (proj2 (proj2 T) h K (conj J H)) as E. cbv beta iota zeta delta [cash desc base rowAt] in E.
 assert (B:(2*S h<=PbK k)%nat) by (unfold PbK;lia).
 set (i:=S (rowIndex z)) in *.
 unfold markFactor. fold i. rewrite <-Z.mul_assoc.
 apply (center_mark (lamT i) (kapT k i) _ _ _ _ h (scale_even i) (res_tower k h i ltac:(lia) B)).
 exact (gain_offset (profile k z) r _ _ _ (coefAt z*impulse k)
        (proj1 (profile_ok k z K Z0)) L E).
Qed.
Theorem marker_formula k r a z u j h :
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 let i:=rowIndex z in let d:=profile k z in
 exists q,15*(AP (dP d)-(valueAt d r u j-3))=
   15*target k i+markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K T J H Z0 L i d.
 destruct (center_offset k r a z u j h K T J H Z0 L) as [q T0].
 destruct (small_target k h i ltac:(lia) ltac:(unfold PbK;lia) ltac:(lia)) as [b U].
 unfold yT in U. change (AP (dP d)-(cT k (S i)-3)=target k i+b*mZ h) in U.
 fold i d in T0. exists (15*b+q).
 rewrite Z.mul_add_distr_r,<- (Z.mul_assoc 15 b (mZ h)). lia.
Qed.
Definition pairFactor z u :=
 markFactor z (S u) (S u/2)+4*markFactor z (S (S u)) (S (S u)/2).
Theorem hit_formula k r a z u h :
 let d:=profile k z in
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 exists q,15*hitAt d r u=15*bill k (rowIndex z)+pairFactor z u*impulse k+q*mZ h.
Proof.
 intros d K T J H Z0 F G.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (marker_formula k r a z (S u) (S u/2) h K T J H Z0
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [q Q].
 destruct (marker_formula k r a z (S (S u)) (S (S u)/2) h K T J H Z0
    ltac:(pose proof (Nat.Div0.mul_div_le (S (S u)) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 unfold hitAt,feeAt.
 rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
 rewrite hit_closed by exact (proj1 R).
 exact (combine_markers _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R) W Q B).
Qed.
Definition deltaAt z u j := markFactor z u j/15.
Definition corrected k z u j := target k (rowIndex z)+deltaAt z u j*impulse k.
Definition lastShift k z u := corrected k z u (u/2).
Definition correctedHit k z u := lastShift k z (S u)+4*lastShift k z (S (S u))+19.
Lemma divisible_coef z : (15|coefAt z).
Proof. exact (proj1 (proj2 (coef_ok z))). Qed.
Lemma delta_exact z u j :
 markFactor z u j=15*deltaAt z u j.
Proof.
 unfold deltaAt. assert (H:(15|markFactor z u j)).
 { unfold markFactor. apply Z.divide_mul_r,divisible_coef. }
 destruct H as [a E]. rewrite E,Z.div_mul by lia. ring.
Qed.
Theorem plain_marker k r a z u j h :
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 let d:=profile k z in let v:=valueAt d r u j in
 v mod mZ h=(AP (dP d)+3-corrected k z u j) mod mZ h.
Proof.
 intros K T J H Z0 L d v.
 destruct (marker_formula k r a z u j h K T J H Z0 L) as [q E].
 fold d v in E. rewrite delta_exact,<-Z.mul_assoc in E.
 apply (cancel15 _ _ _ q). unfold corrected. lia.
Qed.
Theorem plain_hit k r a z u h :
 let d:=profile k z in
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 hitAt d r u mod mZ h=correctedHit k z u mod mZ h.
Proof.
 intros d K T J H Z0 F G.
 destruct (hit_formula k r a z u h K T J H Z0 F G) as [q E].
 fold d in E. unfold pairFactor in E. rewrite !delta_exact in E.
 symmetry. apply (cancel15 _ _ _ q).
 unfold correctedHit,lastShift,corrected,bill in *.
 rewrite Z.mul_sub_distr_l,E. ring.
Qed.
End VariablePrice.
