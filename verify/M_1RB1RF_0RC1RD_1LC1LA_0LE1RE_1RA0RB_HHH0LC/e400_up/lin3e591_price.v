From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e39_inst lin3e41_tow lin3e573_order lin3e579_speed lin3e38_lvl lin3e267_law lin3e35_kap lin3e572_depth lin3e579_capital lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e555_order lin3e588_cost lin3e9_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT cT PL mZ P0K.
From L3 Require Import lin3e591_orbit lin3e591_mark.
Local Open Scope Z_scope.
Definition markFactor z u j :=
 gainAt (lamT (S (rowIndex z))) u j*adjustment z.
Lemma center_offset k x y z u j h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 (j<=u)%nat ->
 exists q,15*(cT k (S (rowIndex z))-valueAt (profile k z) (amount k z) u j)=
   markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K X Y J H Z0 (_ & _ & _ & V) L.
 pose proof (account_offset k x y h z K X Y J H) as E.
 rewrite V in E. cbv beta iota zeta delta [cash desc base rowAt] in E.
 assert (B:(2*S h<=PbK k)%nat) by (unfold PbK;lia).
 set (i:=S (rowIndex z)) in *.
 unfold markFactor. fold i. rewrite <-Z.mul_assoc.
 apply (center_mark (lamT i) (kapT k i) _ _ _ _ h (scale_even i) (res_tower k h i ltac:(lia) B)).
 exact (gain_offset (profile k z) (amount k z) _ _ _ (adjustment z*impulse k)
        (proj1 (profile_ok k z K Z0)) L E).
Qed.
Theorem marker_formula k x y z u j h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 (j<=u)%nat ->
 let i:=rowIndex z in let d:=profile k z in
 exists q,15*(AP (dP d)-(valueAt d (amount k z) u j-3))=
   15*target k i+markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K X Y J H Z0 V L i d.
 destruct (center_offset k x y z u j h K X Y J H Z0 V L) as [q T].
 destruct (small_target k h i ltac:(lia) ltac:(unfold PbK;lia) ltac:(lia)) as [b U].
 unfold yT in U. change (AP (dP d)-(cT k (S i)-3)=target k i+b*mZ h) in U.
 fold i d in T. exists (15*b+q).
 rewrite Z.mul_add_distr_r,<- (Z.mul_assoc 15 b (mZ h)). lia.
Qed.
