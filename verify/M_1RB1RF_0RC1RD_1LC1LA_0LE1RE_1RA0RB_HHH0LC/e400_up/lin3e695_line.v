From L3 Require lin3e267_law lin3e269_low lin3e270_range lin3e316_wide lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w3 lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e437_six lin3e581_range lin3e584_row lin3e645_wide lin3e658_general lin3e695_drop lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e41_tow lin3e316_wide.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e108_end.UKg AP lin3b1_jump.LpN.
Local Open Scope nat_scope.
Local Opaque lin3e678_range.startBand lin3e678_range.endBand.
Local Open Scope nat_scope.
Local Transparent lin3e678_range.startBand.
From L3 Require Import lin3e269_low lin3e270_range.
Local Open Scope nat_scope.
Local Opaque lin3e678_range.startBand lin3e9_inv.kap.
From L3 Require Import lin3e267_law.
Local Open Scope nat_scope.
Local Opaque lin3e15_cross.WokG mZ lin3e678_scale.dropScale lin3e675_drop.dropAt.
From L3 Require Import lin3e695_drop lin3e39_ncfz lin3e40_x lin3e437_six lin3e38_lvl lin3e39_inst lin3e40_w3 lin3e40_w4 lin3e41_fin lin3e581_range lin3e584_row lin3e645_wide lin3e658_general.
Local Open Scope nat_scope.
Local Opaque mZ PL AP target.
Lemma profiles_lined k z : 7<=k -> z<=k -> linedUp (profile k z).
Proof.
 intros K Z0. split;[exact (proj2 (proj2 (broad_profile k z K Z0)))|].
 split;[change (1<=span k (rowIndex z));unfold span;lia|].
 destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 destruct (small_residue k (span k (rowIndex z)) (rowIndex z) ltac:(lia) ltac:(lia) ltac:(lia)) as [q E].
 exists (target k (rowIndex z)),q. exact (conj (in_range k (rowIndex z) ltac:(lia)) E).
Qed.
Lemma from_params d P h c T q :
 wide d -> 1<=h -> dP d=P -> dh d=h -> dc d=c ->
 room P h T -> (AP P-(c-3)=T+q*mZ h)%Z -> linedUp d.
Proof.
 intros W L B H C R E. unfold linedUp. cbv zeta.
 split;[exact W|]. rewrite H,C,B. exact (conj L (ex_intro _ T (ex_intro _ q (conj R E)))).
Qed.
Lemma room_at k h i :
 3<=k -> span k i=h -> room (PL k (S (S i))) h (target k i).
Proof. intros K <-. apply in_range;lia. Qed.
Lemma third_lined k : 7<=k -> linedUp (d4K k 0 0 0).
Proof.
 intro K.
 destruct (small_residue k (k+9) 1 ltac:(lia) (Hj9 k ltac:(lia)) ltac:(pose proof (P3_ka k ltac:(lia));lia)) as [q E].
 refine (from_params _ (PL k 3) (k+9) _ _ _ _ ltac:(lia) _ _ _ (room_at k (k+9) 1 ltac:(lia) ltac:(unfold span;lia)) E).
 - split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
   exact (conj (proj2 (clsX_D ucb3 (or_introl eq_refl))) (wokG4_K k ltac:(lia))).
 - reflexivity.
 - reflexivity.
 - exact (c4h_eq k).
Qed.
Lemma second_lined k : 7<=k -> linedUp (secondD k).
Proof.
 intro K. split;[exact (wide_middle k _ _ _ ltac:(lia))|].
 split;[change (1<=k+7);lia|].
 destruct (width_div (k+7) (PL k 2) ltac:(pose proof (P3_ka k ltac:(lia));lia)) as [a A].
 exists (target k 0),(2*a+c3z k/mZ (k+7))%Z. split;[exact (room_at k (k+7) 0 ltac:(lia) ltac:(unfold span;lia))|].
 change (AP (PL k 2)-(c3z k mod mZ (k+7)-3)=target k 0+(2*a+c3z k/mZ (k+7))*mZ (k+7))%Z.
 pose proof (land3_c3z k ltac:(lia)) as G.
 change (AP (PL k 2)-(c3z k-3)=2*mZ (PL k 2)+target k 0)%Z in G.
 rewrite A in G. pose proof (Z.div_mod (c3z k) (mZ (k+7)) ltac:(pose proof (mZ_pos (k+7));lia)).
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
