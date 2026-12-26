From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e39_inst lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e38_lvl lin3e267_law lin3e35_kap lin3e581_range lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e588_cost lin3e9_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT cT PL mZ P0K.
From L3 Require Import lin3e591_transfer lin3e591_orbit lin3e591_price lin3e591_hit lin3e538_size lin3e493_match.
Local Open Scope Z_scope.
Definition deltaAt z u j := markFactor z u j/15.
Definition corrected k z u j := target k (rowIndex z)+deltaAt z u j*impulse k.
Definition lastShift k z u := corrected k z u (u/2).
Definition correctedHit k z u := lastShift k z (S u)+4*lastShift k z (S (S u))+19.
Lemma adjustment_fifteen z : (15|adjustment z).
Proof.
 induction z as [|z IH].
 - change (15|gainDown (lamT 2)*scaled4 8 1).
   apply Z.divide_mul_r. exact (proj1 (factors4 8 1)).
 - change (15|gainDown (lamT (S (rowIndex z)))*adjustment z).
   apply Z.divide_mul_r. exact IH.
Qed.
Lemma delta_exact z u j :
 markFactor z u j=15*deltaAt z u j.
Proof.
 unfold deltaAt. assert (H:(15|markFactor z u j)).
 { unfold markFactor. apply Z.divide_mul_r,adjustment_fifteen. }
 destruct H as [a E]. rewrite E,Z.div_mul by lia. ring.
Qed.
Theorem plain_marker k x y z u j h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 (j<=u)%nat ->
 let d:=profile k z in let v:=valueAt d (amount k z) u j in
 v mod mZ h=(AP (dP d)+3-corrected k z u j) mod mZ h.
Proof.
 intros K X Y J H Z0 V L d v.
 destruct (marker_formula k x y z u j h K X Y J H Z0 V L) as [q E].
 fold d v in E. rewrite delta_exact,<-Z.mul_assoc in E.
 apply (cancel15 _ _ _ q). unfold corrected. lia.
Qed.
Theorem plain_hit k x y z u h :
 let d:=profile k z in let r:=amount k z in
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 hitAt d r u mod mZ h=correctedHit k z u mod mZ h.
Proof.
 intros d r K X Y J H Z0 V F G.
 destruct (hit_formula k x y z u h K X Y J H Z0 V F G) as [q E].
 fold d r in E. unfold pairFactor in E. rewrite !delta_exact in E.
 symmetry. apply (cancel15 _ _ _ q).
 unfold correctedHit,lastShift,corrected,bill in *.
 rewrite Z.mul_sub_distr_l,E. ring.
Qed.
