From L3 Require lin3e15_ucls lin3e267_law lin3e28_merge lin3e35_hcr lin3e38_lvl lin3e38_sz lin3e41_tow lin3e503_direct lin3e522_pattern lin3e579_res lin3e584_row lin3e9_inv lin3e9_unit.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e15_ucls lin3e503_direct lin3e579_res lin3e38_lvl lin3e267_law lin3e584_row lin3e522_pattern lin3e9_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT PL mZ lin3e35_kap.P0K.
From L3 Require Import lin3e38_sz lin3e35_hcr lin3e28_merge.
Local Open Scope Z_scope.
Definition mergeCode X h := Z.to_N ((-(4*X+20)) mod 4^Z.of_nat (S (S h))).
Lemma corrected_debit k i h X r :
 let P:=PL k (S (S i)) in
 (3<=k)%nat -> (h<=PL k 2)%nat ->
 r mod mZ h=(AP P+3-X) mod mZ h ->
 Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h)))=mergeCode X h.
Proof.
 intros P K H E.
 destruct (residue_diff (r mod mZ h) _ _ (mZ_pos h)
   (eq_trans (Z.mod_mod r (mZ h) ltac:(pose proof (mZ_pos h);lia)) E)) as [w W].
 rewrite (AP_R P (regPL k _ K)) in W.
 pose proof (pow4_L P) as U.
 destruct (window_multiple k h i K H) as [q D]. fold P in D. rewrite D in U.
 assert (M:4^Z.of_nat (S (S h))=4*mZ h).
 { change (4^Z.of_nat (S (S h))=4*4^Z.of_nat (S h)).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 unfold mergeCode. rewrite M.
 replace (12*Z.of_nat P+16+4*(r mod mZ h)) with
    (-(4*X+20)+(2*q+w)*(4*mZ h)).
 - rewrite Z_mod_plus_full. reflexivity.
 - replace ((2*q+w)*(4*mZ h)) with (8*(q*mZ h)+4*(w*mZ h)) by ring. lia.
Qed.
Theorem corrected_merge k z h X r :
 let d:=profile k z in let P:=dP d in
 (60<=k)%nat -> (z<=k)%nat -> (h<PL k 2)%nat ->
 dlo d<=r<=dM d -> LandG (dcl d) P (Z.to_N r) ->
 r mod mZ h=(AP P+3-X) mod mZ h ->
 mwin false P h h (mergeCode X h)=true -> merge_test P (dD0 d) r.
Proof.
 intros d P K H U B L F T. destruct (profile_ok k z K H) as [D R]. fold d in D,R.
 destruct D as (_ & _ & Cl & A & _ & _ & E & _ & G & D0 & Hi & _ & _ & _ & Y).
 assert (J:(4<=P)%nat) by (unfold P;pose proof (proj1 (proj1 R));lia).
 rewrite <-(corrected_debit k (rowIndex z) h X r ltac:(lia) ltac:(lia) F) in T.
 exact (any_pattern P J _ _ eq_refl E G (dcl d) h h (r mod mZ h)
     r Cl ltac:(lia) L Y ltac:(unfold P;lia) eq_refl T).
Qed.
