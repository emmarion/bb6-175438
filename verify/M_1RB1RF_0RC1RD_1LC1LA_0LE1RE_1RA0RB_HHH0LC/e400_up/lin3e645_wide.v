From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_class lin3e270_complete lin3e270_range lin3e35_kap lin3e38_lvl lin3e40_w3 lin3e40_x lin3e41_tow lin3e581_range lin3e584_row lin3e42_fast lin3e579_speed lin3e592_limit lin3e592_base lin3e579_class lin3e579_tower.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma all_width k z :
 7<=k -> z<=k -> let j:=childH k (rowIndex z) in 2*S j<=PbK k /\ j<=PL k 2.
Proof.
 intros K Z0 j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
Theorem all_profiles k z :
 7<=k -> 2<=z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K [J Z0]. destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 split.
 - destruct z as [|z];[lia|]. unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
 - split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
   unfold profile. apply generated_class;lia.
Qed.
Lemma lock_width k z u v :
 k<lock z u -> u<=v ->
 S (childH k (rowIndex z))<=speed (S (rowIndex z))*(v-v/2)+2*speed (S (rowIndex z)).
Proof.
 intros K U. unfold lock in K. unfold childH,span.
 pose proof (speed_room z) as T.
 assert (A:u/2<=v-v/2) by (pose proof (Nat.Div0.mul_div_le u 2);pose proof (Nat.Div0.mul_div_le v 2);lia).
 pose proof (Nat.mul_le_mono_l _ _ (speed (S (rowIndex z))) A).
 rewrite Nat.mul_add_distr_l in K. unfold rowIndex in *. lia.
Qed.
