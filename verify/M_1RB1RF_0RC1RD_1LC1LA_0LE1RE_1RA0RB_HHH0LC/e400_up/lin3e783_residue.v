From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_law lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e573_order lin3e579_speed lin3e584_row lin3e591_mark lin3e591_orbit lin3e9_inv lin3e9_unit lin3e591_hit lin3e229_hit lin3e271_full lin3e570_block lin3e570_row lin3e570_slots lin3e573_land lin3e581_range lin3e493_match lin3e591_transfer lin3e644_coeff lin3e645_formula.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residueAt k z r A h :=
 offsetAt h (lamT (S (rowIndex z))) (capital (profile k z) r) (A*impulse k).
Section Input.
Variable f:nat->Z.
Hypothesis ok:forall z,coeff z (f z).
Lemma input_center k r z u j h :
 (60<=k)%nat -> residueAt k z r (f z) h ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 exists q,15*(cT k (S (rowIndex z))-valueAt (profile k z) r u j)=
   markFactor f z u j*impulse k+q*mZ h.
Proof.
 intros K T J H Z0 L.
 unfold residueAt in T. rename T into E.
 assert (B:(2*S h<=PbK k)%nat) by (unfold PbK;lia).
 set (i:=S (rowIndex z)) in *.
 unfold markFactor. fold i. rewrite <-Z.mul_assoc.
 apply (center_mark (lamT i) (kapT k i) _ _ _ _ h (scale_even i) (res_tower k h i ltac:(lia) B)).
 exact (gain_offset (profile k z) r _ _ _ (f z*impulse k)
        (proj1 (profile_ok k z K Z0)) L E).
Qed.
Theorem input_marker k r z u j h :
 (60<=k)%nat -> residueAt k z r (f z) h ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 let i:=rowIndex z in let d:=profile k z in
 exists q,15*(AP (dP d)-(valueAt d r u j-3))=
   15*target k i+markFactor f z u j*impulse k+q*mZ h.
Proof.
 intros K T J H Z0 L i d.
 destruct (input_center k r z u j h K T J H Z0 L) as [q T0].
 destruct (small_target k h i ltac:(lia) ltac:(unfold PbK;lia) ltac:(lia)) as [b U].
 unfold yT in U. change (AP (dP d)-(cT k (S i)-3)=target k i+b*mZ h) in U.
 fold i d in T0. exists (15*b+q).
 rewrite Z.mul_add_distr_r,<- (Z.mul_assoc 15 b (mZ h)). lia.
Qed.
Theorem input_hit k r z u h :
 let d:=profile k z in
 (60<=k)%nat -> residueAt k z r (f z) h ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 exists q,15*hitAt d r u=15*bill k (rowIndex z)+pairFactor f z u*impulse k+q*mZ h.
Proof.
 intros d K T J H Z0 F G.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (input_marker k r z (S u) (S u/2) h K T J H Z0
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [q Q].
 destruct (input_marker k r z (S (S u)) (S (S u)/2) h K T J H Z0
    ltac:(pose proof (Nat.Div0.mul_div_le (S (S u)) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 unfold hitAt,feeAt.
 rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
 rewrite hit_closed by exact (proj1 R).
 exact (combine_markers _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R) W Q B).
Qed.
Theorem marker_residue k r z u j h :
 (60<=k)%nat -> residueAt k z r (f z) h ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 let d:=profile k z in let v:=valueAt d r u j in
 v mod mZ h=(AP (dP d)+3-corrected f k z u j) mod mZ h.
Proof.
 intros K T J H Z0 L d v.
 destruct (input_marker k r z u j h K T J H Z0 L) as [q E].
 fold d v in E. rewrite (delta_exact f ok),<-Z.mul_assoc in E.
 apply (cancel15 _ _ _ q). unfold corrected. lia.
Qed.
Theorem hit_residue k r z u h :
 let d:=profile k z in
 (60<=k)%nat -> residueAt k z r (f z) h ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 hitAt d r u mod mZ h=correctedHit f k z u mod mZ h.
Proof.
 intros d K T J H Z0 F G.
 destruct (input_hit k r z u h K T J H Z0 F G) as [q E].
 fold d in E. unfold pairFactor in E. rewrite !(delta_exact f ok) in E.
 symmetry. apply (cancel15 _ _ _ q).
 unfold correctedHit,lastShift,corrected,bill in *.
 rewrite Z.mul_sub_distr_l,E. ring.
Qed.
End Input.
