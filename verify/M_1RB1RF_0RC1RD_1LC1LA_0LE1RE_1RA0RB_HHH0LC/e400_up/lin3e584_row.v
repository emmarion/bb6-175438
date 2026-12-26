From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e572_step lin3e267_class lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e40_x lin3e39_ncfz lin3e270_complete lin3e581_range.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rowIndex z := S (S z).
Definition rowClass z := match z with O=>ucf3A | S _=>ucb3 end.
Definition profile k z :=
 descriptor k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0.
Lemma profile_zero k : profile k 0=d5K k 0 0 0.
Proof.
 unfold profile,d5K. replace (span k (rowIndex 0)) with (k+11) by (unfold span,rowIndex;lia).
 reflexivity.
Qed.
Lemma profile_next k z : nextRow (profile k z) (profile k (S z)).
Proof. split;[reflexivity|]. split;reflexivity. Qed.
Lemma profile_width k z :
 60<=k -> z<=k ->
 let j:=childH k (rowIndex z) in
 2*S j<=PbK k /\ j<=PL k 2 /\ k+3<=3*P0K k.
Proof.
 intros K H j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
Theorem profile_ok k z :
 60<=k -> z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)).
Proof.
 intros K H. destruct (profile_width k z K H) as (U & V & _).
 unfold childH in U,V. split;[|exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))].
 destruct z as [|z].
 - rewrite profile_zero. apply fifth_ok. lia.
 - unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
Qed.
