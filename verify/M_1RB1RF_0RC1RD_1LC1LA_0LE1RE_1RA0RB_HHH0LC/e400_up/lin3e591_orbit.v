From L3 Require lin3e20_zone lin3e267_law lin3e27_geo lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_fin lin3e516_value lin3e522_origin lin3e522_turn lin3e538_size lin3e550_first lin3e565_tail lin3e566_law lin3e566_weight lin3e567_identify lin3e567_pair lin3e568_cut lin3e584_row lin3e586_orbit lin3e591_transfer lin3e93_sweep.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e565_tail lin3e38_lvl lin3e267_law lin3e35_kap lin3e41_fin lin3e20_zone lin3e566_law lin3e566_weight lin3e568_cut lin3e550_first lin3e584_row lin3e586_orbit lin3e567_pair lin3e567_identify lin3e522_origin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT cT PL lin3e9_inv.mZ P0K PbK.
From L3 Require Import lin3e591_transfer lin3e522_turn lin3e538_size lin3e516_value lin3e93_sweep.
Local Open Scope Z_scope.
Fixpoint adjustment z :=
 match z with
 | O=>gainDown (lamT 2)*scaled4 8 1
 | S i=>gainDown (lamT (S (rowIndex i)))*adjustment i
 end.
Definition impulse k := 87+30*p4 k.
Lemma first_offset k x y h :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y -> (2*S h<=P0K k)%nat ->
 offsetAt h (lamT 2) (thirdBase k) (scaled4 8 1*impulse k).
Proof.
 intros K X Y J.
 assert (B:(0<thirdLength x)%nat) by (pose proof (proj1 (proj2 Y));lia).
 pose proof (third_mass k x 0 K X B) as V.
 rewrite (third_formula k x 0 K X B),(third_budget k x 0 K X B) in V.
 unfold thirdPrice in V. rewrite Z.pow_0_r,Z.mul_1_l in V.
 destruct (transferred_pair k 3 1 h K J) as (u & v & _ & F).
 exists v. rewrite <-V.
 assert (A:scaled4 8 1*impulse k=tilt k 3 1).
 { unfold scaled4,impulse,tilt,lin3e522_turn.stretched,variation.
   rewrite <-Z.mul_assoc,<-Z.mul_assoc. rewrite (Z.mul_comm (bump 8)). reflexivity. }
 rewrite A. exact F.
Qed.
Lemma account_fields k z :
 sizeR (accountAt k z)=PL k (S (S (rowIndex z))) /\
 scaleR (accountAt k z)=lamT (S (rowIndex z)).
Proof.
 induction z as [|z [B A]];[split;reflexivity|].
 change (Pnx (sizeR (accountAt k z))=PL k (S (S (S (rowIndex z)))) /\
    lamNext (scaleR (accountAt k z))=lamT (S (S (rowIndex z)))).
 rewrite B,A,PL_S,lamT_S. split;reflexivity.
Qed.
Theorem account_offset k x y h z :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat ->
 offsetAt h (lamT (S (rowIndex z))) (totalR (accountAt k z)) (adjustment z*impulse k).
Proof.
 intros K X Y J L. induction z as [|z IH].
 - change (offsetAt h (lamT 3) (childWeight (PL k 3) (lamT 2) (thirdBase k))
      (gainDown (lamT 2)*scaled4 8 1*impulse k)).
   rewrite lamT_S,<-Z.mul_assoc.
   exact (offset_child h (PL k 3) _ _ _ (Nat.lt_le_trans _ _ _ L (sizes_grow k 1))
      (first_offset k x y h K X Y J)).
 - change (offsetAt h (lamT (S (S (rowIndex z))))
     (childWeight (sizeR (accountAt k z)) (scaleR (accountAt k z)) (totalR (accountAt k z)))
     (gainDown (lamT (S (rowIndex z)))*adjustment z*impulse k)).
   destruct (account_fields k z) as [P E]. rewrite P,E,lamT_S,<-Z.mul_assoc.
   exact (offset_child _ _ _ _ _ (Nat.lt_le_trans _ _ _ L (sizes_grow k (rowIndex z))) IH).
Qed.
