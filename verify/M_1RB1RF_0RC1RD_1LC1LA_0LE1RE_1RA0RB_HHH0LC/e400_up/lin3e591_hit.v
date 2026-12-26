From L3 Require lin3b1_jump lin3e229_hit lin3e267_law lin3e271_full lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e38_sz lin3e550_first lin3e568_cut lin3e570_block lin3e570_row lin3e570_slots lin3e573_land lin3e581_range lin3e584_plan lin3e584_row lin3e588_cost lin3e591_orbit lin3e591_price lin3e9_inv lin3e9_unit.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e570_row lin3e573_land lin3e570_slots lin3e570_block lin3e229_hit lin3e271_full lin3e38_lvl lin3e267_law lin3e35_kap lin3e581_range lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e588_cost lin3e9_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT PL mZ P0K.
From L3 Require Import lin3e591_orbit lin3e591_price lin3e38_sz lin3e35_hcr lin3b1_jump.
Local Open Scope Z_scope.
Lemma hit_shift P b c d : RegSz P ->
 hitY P b c d=(AP P-(b-3))+4*(AP P-(c-3))+19+4^Z.of_nat (S P)*(32*(d-b)-2).
Proof.
 intro R. rewrite (AP_R P R).
 pose proof (pow4_L P) as T.
 replace (6*Z.of_N (LpN P)) with (2*4^Z.of_nat (S P)-2) by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold hitY. ring.
Qed.
Lemma combine_markers P b c d m A B T V q r w :
 RegSz P -> 4^Z.of_nat (S P)=w*m ->
 15*(AP P-(b-3))=15*T+A*V+q*m ->
 15*(AP P-(c-3))=15*T+B*V+r*m ->
 exists t,15*hitY P b c d=15*(5*T+19)+(A+4*B)*V+t*m.
Proof.
 intros R W X Y. exists (q+4*r+15*w*(32*(d-b)-2)).
 rewrite hit_shift,W by exact R.
 replace (15*(AP P-(b-3)+4*(AP P-(c-3))+19+w*m*(32*(d-b)-2))) with
   (15*(AP P-(b-3))+4*(15*(AP P-(c-3)))+15*19+15*w*m*(32*(d-b)-2)) by ring.
 rewrite X,Y. ring.
Qed.
Definition pairFactor z u :=
 markFactor z (S u) (S u/2)+4*markFactor z (S (S u)) (S (S u)/2).
Theorem hit_formula k x y z u h :
 let d:=profile k z in let r:=amount k z in
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 exists q,15*hitAt d r u=15*bill k (rowIndex z)+pairFactor z u*impulse k+q*mZ h.
Proof.
 intros d r K X Y J H Z0 V F G.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (marker_formula k x y z (S u) (S u/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [q Q].
 destruct (marker_formula k x y z (S (S u)) (S (S u)/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le (S (S u)) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 unfold hitAt,feeAt.
 rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
 rewrite hit_closed by exact (proj1 R).
 exact (combine_markers _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R) W Q B).
Qed.
