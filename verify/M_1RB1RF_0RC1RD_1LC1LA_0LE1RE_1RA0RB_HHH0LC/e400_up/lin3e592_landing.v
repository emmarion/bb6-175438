From L3 Require lin3e15_cross lin3e20_zone lin3e269_low lin3e270_range lin3e35_hcr lin3e38_lvl lin3e38_sz lin3e39_ncfz lin3e41_fin lin3e538_unit lin3e584_row lin3e591_adjust lin3e592_base lin3e592_last lin3e592_limit lin3e592_space lin3e93_sweep lin3e9_inv lin3e9_unit lin3s7_blk.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e41_fin lin3e584_row lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_base lin3e35_hcr lin3e592_limit lin3e38_lvl lin3s7_blk lin3e9_inv lin3e591_adjust lin3e269_low lin3e270_range lin3e592_space lin3e592_last.
Local Open Scope nat_scope.
Local Open Scope N_scope.
From Coq Require Import NArith.
From L3 Require Import lin3e538_unit lin3e9_unit lin3e20_zone lin3e38_sz lin3e15_cross lin3e39_ncfz lin3e93_sweep.
Local Open Scope Z_scope.
Lemma aligned_AP k i : (3<=k)%nat -> (4|AP (sizeAt k i)).
Proof.
 intro K. set (P:=sizeAt k i).
 rewrite (AP_R P (regPL k _ K)).
 pose proof (pow4_L P) as L.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 assert (A:Z.of_nat P=4*Z.of_nat (PL k (S i))+8).
 { unfold P,sizeAt. rewrite PL_S. unfold Pnx. lia. }
 exists (2*4^Z.of_nat P-3*Z.of_nat (PL k (S i))-9). lia.
Qed.
Lemma corrected_suffix k z u j :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat ->
 corrected k z u j mod 16=8.
Proof.
 intros I0 J. pose proof (base_room z u) as B.
 pose proof (shifted_last _ _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (mark_div z u j J)) (marker_shape k z u j)) as E.
 destruct (target_suffix k _ I0) as [q Q].
 rewrite Q in E. rewrite !Z.mod_eq in * by lia. lia.
Qed.
Lemma slide_landing k i h X :
 let P:=sizeAt k i in
 (3<=k)%nat -> (5<=h<=P)%nat -> 8*Z.of_nat P+11<=p4 h ->
 0<=X<p4 h -> X mod 16=8 -> okW (lowW (Z.to_N X) h) ->
 WokG X ucb3 P h 3=true.
Proof.
 intros P K J B U R O.
 set (c:=AP P+3-X).
 destruct (aligned_AP k i K) as [v E]. fold P in E.
 assert (M:c mod 4=3) by (unfold c;rewrite !Z.mod_eq in * by lia;lia).
 assert (V:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 assert (D:Z.of_N (Z.to_N X)=X) by (rewrite Z2N.id;lia).
 assert (G:X<mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-p4_eq by lia. lia. }
 assert (A:Z.to_N ((AP P+0-(c-3)) mod mZ h)=Z.to_N X).
 { replace (AP P+0-(c-3)) with X by (unfold c;lia). rewrite Z.mod_small by lia. reflexivity. }
 assert (T:(Z.to_N X mod 16=8)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod,D;exact R).
 pose proof (next_landing P h c _ J ltac:(lia) M A ltac:(lia) T O) as F.
 unfold WokG in *. rewrite M in F. change (3 mod 4) with 3.
 replace (AP P+uD ucb3-(c-3)) with (X+uD ucb3-(3-3)) in F by (unfold c;lia). exact F.
Qed.
