From L3 Require lin3e229_hit lin3e267_law lin3e35_kap lin3e38_lvl lin3e41_tow lin3e493_match lin3e550_first lin3e568_cut lin3e570_row lin3e573_order lin3e581_paid lin3e581_range lin3e584_plan lin3e584_row lin3e588_cost lin3e591_hit lin3e591_price lin3e592_base lin3e622_adj lin3e622_gate lin3e9_inv.
From Coq Require Import NArith ZArith Arith Lia List.
From L3 Require Import lin3e584_row lin3e591_price lin3e591_hit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e93_sweep.p4.
From L3 Require Import lin3e592_base lin3e493_match lin3e622_adj lin3e622_gate lin3e591_hit lin3e229_hit lin3e267_law lin3e35_kap lin3e38_lvl lin3e550_first lin3e568_cut lin3e570_row lin3e581_range lin3e584_plan lin3e584_row lin3e588_cost lin3e591_price lin3e9_inv lin3e41_tow lin3e581_paid lin3e573_order.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque hitY markFactor target mZ lin3e591_orbit.impulse profile amount.
Definition openingY k z u t :=
 let d:=profile k z in let r:=amount k z in
 hitY (dP d) (rowPrice d r u) (rowPrice d r (S u)) t.
Theorem adjacent_formula k x y z u h t :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 openingY k z u t mod mZ h=adjacentHit k z u mod mZ h.
Proof.
 intros K X Y J H Z0 V.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (marker_formula k x y z u (u/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) as [q Q].
 destruct (marker_formula k x y z (S u) (S u/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 destruct (combine_markers _ _ _ t _ _ _ _ _ _ _ _ (proj1 R) W Q B) as [a A].
 unfold valueAt in A.
 pose proof (adjacent_shape k z u) as F. symmetry. apply (cancel15 _ _ _ a).
 unfold openingY,rowPrice. unfold adjacent,bill in F. lia.
Qed.
Theorem adjacent_admts k x y z u t :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (z<=k)%nat -> linked k z -> (lock z u<=k)%nat ->
 0<=openingY k z u t -> accepts (dP (profile k z)) (openingY k z u t).
Proof.
 intros K X Y Z0 L Lock B.
 destruct (adjacent_test k z u Lock) as (a & h & v & [H W] & G).
 rewrite <-(adjacent_formula k x y z u h t K X Y H W Z0 L) in G.
 exists a,h,v.
 assert (Q:Z.to_N (openingY k z u t mod mZ h)=(Z.to_N (openingY k z u t) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
