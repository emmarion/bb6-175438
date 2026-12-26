From L3 Require lin3e15_cross lin3e15_ucls lin3e316_wide lin3e38_sz lin3e40_reg lin3e40_x lin3e41_tow lin3e573_order lin3e579_res lin3e584_row lin3e591_land lin3e644_coeff lin3e644_row lin3e645_formula lin3e645_use lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e573_order lin3e584_row lin3e9_inv lin3e9_unit lin3e15_cross lin3e15_ucls lin3e591_land lin3e644_row lin3e644_coeff.
Import ListNotations.
From L3 Require Import lin3e645_use.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
From L3 Require Import lin3e645_formula lin3e579_res lin3e40_x lin3e40_reg lin3e316_wide lin3e38_sz.
Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e38_lvl.PL AP WokG mZ.
Local Open Scope Z_scope.
Local Transparent WokG.
Lemma broad_range P cl r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=AP P ->
 RangeZG cl P r.
Proof.
 intros R [C U] [L B]. destruct (wide_bounds P R) as (_ & T & _).
 pose proof (uOK_ub _ (proj1 C)). split;[exact L|].
 unfold RloG in L. lia.
Qed.
Lemma broad_correction P cl h X r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=AP P ->
 r mod 4=3 -> r mod mZ h=(AP P+3-X) mod mZ h ->
 WokG X cl P h 3=true -> LandG cl P (Z.to_N r).
Proof.
 intros R C B D E W. apply (WokG_land cl P h (r mod mZ h)).
 - destruct (residue_diff _ _ _ (mZ_pos h) E) as [q Q].
   unfold WokG in *. rewrite mod_mZ_4,D. change (3 mod 4) with 3 in W.
   replace (AP P+uD cl-(r mod mZ h-3)) with
     (X+uD cl-(3-3)+(r/mZ h-q)*mZ h).
   + rewrite Z_mod_plus_full. exact W.
   + pose proof (Z.div_mod r (mZ h) ltac:(pose proof (mZ_pos h);lia)).
     rewrite Z.mul_sub_distr_r,(Z.mul_comm (r/mZ h)). lia.
 - rewrite Z2N.id by lia. reflexivity.
 - rewrite Z2N.id by lia. exact (broad_range P cl r R C B).
Qed.
Local Open Scope nat_scope.
Local Opaque WokG.
Lemma broad_mark f k z r a u j :
 let d:=profile k z in let v:=valueAt d r u j in
 (forall i,coeff i (f i)) -> 60<=k -> z<=k -> rowFacts k z r a (f z) ->
 j<=u/2 -> (dlo d<=v<=AP (dP d))%Z -> markCert f k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v).
Proof.
 intros d v B K Z0 H J V (h & [U W] & L & _).
 assert (I:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (lin3e645_formula.plain_marker f B k r a z u j h K H U W Z0 I) as E.
 exact (broad_correction (dP d) (rowClass z) h _ v (proj1 (proj2 (profile_ok k z K Z0)))
   (profile_class z) V (row_mod4 k z r u j K Z0 (proj1 (proj2 (proj1 H))) I) E L).
Qed.
