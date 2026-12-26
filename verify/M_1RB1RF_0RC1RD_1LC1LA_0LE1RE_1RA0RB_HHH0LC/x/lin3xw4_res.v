(* lin3xw4_res (stage lin3xw4): the seeds of the shorter child in EVERY row.  lin3xu2 had `windowed` at the root's scale and at row three's; here for row j, any j, from the row's residue alone.
   row_windowed : 7 <= k, j + 4 <= k, x of the residue of row j -> windowed P h x. *)
From L3 Require lin3e41_fin lin3e39_inst lin3e39_inst lin3e41_fin lin3e269_low lin3e39_inst lin3e40_l3 lin3e40_x lin3h78_wide lin3e38_sz lin3xu0_row lin3xu2_enter lin3xu2_seed lin3e774_clock lin3e774_residue lin3e772_index lin3e695_drop lin3e695_line lin3e270_range lin3e269_middle lin3e267_law lin3e437_six lin3e584_row lin3e584_plan lin3e581_range lin3e39_inst lin3e39_ncfz lin3e40_x lin3e40_w3 lin3e40_w4 lin3e41_fin lin3e645_wide lin3e658_general lin3e267_class lin3e20_zone.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e41_tow lin3e38_lvl.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque mZ PL AP lin3e267_law.target.
Local Notation rD := lin3xu0_row.rD.
Local Notation target := lin3e267_law.target.
Local Notation room := lin3e270_range.room.
Lemma target_wide k i : 3<=k -> (3*Z.of_nat (PL k (S (S i)))<=target k i)%Z.
Proof.
 intro K. assert (S0:(8*Z.of_nat (PL k (S (S i)))+8<=target k i)%Z).
 { induction i as [|i IH].
   - pose proof (lin3e40_w3.P3_u k K) as E. pose proof (lin3e269_middle.target_value k 0 K) as T.
     change (lin3e269_middle.powZ 10 0) with 1%Z in T. unfold lin3e269_middle.powZ in T. assert (0<4^Z.of_nat k)%Z by (apply Z.pow_pos_nonneg;lia). lia.
   - rewrite (lin3e41_fin.PL_S k (S (S i))). unfold lin3e20_zone.Pnx. Local Transparent lin3e267_law.target. cbn [lin3e267_law.target]. Local Opaque lin3e267_law.target. lia. }
 lia.
Qed.
Lemma size_room k i : 3<=k -> i<=k+2 -> forall h,h<=lin3e270_range.span k i -> 3*h+4<=PL k (S (S i)).
Proof. intros K I h H. pose proof (lin3e40_w3.P3_ka k K) as A. pose proof (lin3e267_law.sizes_grow k i) as B. unfold lin3e270_range.span in H. lia. Qed.
(* the row's residue with a target that is large against the size *)
Definition seeded d := 3*dh d+4<=dP d /\ exists T q,room (dP d) (dh d) T /\ (AP (dP d)-(dc d-3)=T+q*mZ (dh d))%Z /\ (3*Z.of_nat (dP d)<=T)%Z.
Lemma seeded_from d P h c T q : dP d=P -> dh d=h -> dc d=c -> room P h T -> (AP P-(c-3)=T+q*mZ h)%Z -> (3*Z.of_nat P<=T)%Z -> 3*h+4<=P -> seeded d.
Proof. intros <- <- <- R E B S0. split;[exact S0|]. exact (ex_intro _ T (ex_intro _ q (conj R (conj E B)))). Qed.
Lemma seeded_two k : 7<=k -> seeded (rD k 0).
Proof.
 intro K.
 destruct (lin3e269_low.width_div (k+7) (PL k 2) ltac:(pose proof (lin3e40_w3.P3_ka k ltac:(lia));lia)) as [a A].
 pose proof (lin3e39_inst.land3_c3z k ltac:(lia)) as G. pose proof (Z.div_mod (lin3e39_inst.c3z k) (mZ (k+7)) ltac:(pose proof (mZ_pos (k+7));lia)) as V.
 refine (seeded_from (rD k 0) (PL k 2) (k+7) (lin3e39_inst.c3z k mod mZ (k+7))%Z (target k 0) (2*a+lin3e39_inst.c3z k/mZ (k+7))%Z eq_refl eq_refl eq_refl (lin3e695_line.room_at k (k+7) 0 ltac:(lia) ltac:(unfold lin3e270_range.span;lia)) _ (target_wide k 0 ltac:(lia)) (size_room k 0 ltac:(lia) ltac:(lia) (k+7) ltac:(unfold lin3e270_range.span;lia))).
 change (AP (PL k 2)-(lin3e39_inst.c3z k-3)=2*mZ (PL k 2)+target k 0)%Z in G. rewrite A in G.
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
Lemma seeded_three k : 7<=k -> seeded (rD k 1).
Proof.
 intro K. destruct (lin3e267_law.small_residue k (k+9) 1 ltac:(lia) (lin3e41_fin.Hj9 k ltac:(lia)) ltac:(pose proof (lin3e40_w3.P3_ka k ltac:(lia));lia)) as [q E].
 exact (seeded_from (rD k 1) (PL k 3) (k+9) (lin3e267_law.residue k (k+9) 1) (target k 1) q eq_refl eq_refl (lin3e41_fin.c4h_eq k)
  (lin3e695_line.room_at k (k+9) 1 ltac:(lia) ltac:(unfold lin3e270_range.span;lia)) E (target_wide k 1 ltac:(lia)) (size_room k 1 ltac:(lia) ltac:(lia) (k+9) ltac:(unfold lin3e270_range.span;lia))).
Qed.
Lemma seeded_prof k z : 7<=k -> z<=k -> seeded (rD k (S (S z))).
Proof.
 intros K J. destruct (lin3e645_wide.all_width k z K J) as [U V]. unfold lin3e581_range.childH in U,V. set (i:=lin3e584_row.rowIndex z) in *.
 destruct (lin3e267_law.small_residue k (lin3e270_range.span k i) i ltac:(lia) ltac:(lia) ltac:(lia)) as [q E].
 refine (seeded_from (rD k (S (S z))) (PL k (S (S i))) (lin3e270_range.span k i) (lin3e267_law.residue k (lin3e270_range.span k i) i) (target k i) q _ _ _ _ _ _ _).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact (lin3e270_range.in_range k i ltac:(lia)).
 - exact E.
 - exact (target_wide k i ltac:(lia)).
 - exact (size_room k i ltac:(lia) ltac:(unfold i,lin3e584_row.rowIndex;lia) _ (le_n _)).
Qed.
Theorem row_seeded k j : 7<=k -> j+4<=k -> seeded (rD k j).
Proof. intros K J. destruct j as [|[|z]];[exact (seeded_two k K)|exact (seeded_three k K)|exact (seeded_prof k z K ltac:(lia))]. Qed.
Lemma row_flags k j : dent (rD k j)=false /\ dk0 (rD k j)=dh (rD k j) /\ dD0 (rD k j)=(12*Z.of_nat (dP (rD k j))+16)%Z.
Proof. destruct j as [|[|z]];repeat split;reflexivity. Qed.
Local Open Scope Z_scope.
Theorem seeded_window d x : LvD d -> seeded d -> dent d=false -> dk0 d=dh d -> dD0 d=12*Z.of_nat (dP d)+16 -> x mod mZ (dh d)=dc d ->
 lin3e38_sz.RegSz (dP d) -> lin3xu2_seed.windowed (dP d) (dh d) x.
Proof.
 intros D (S3 & T & q & (R1 & R2 & R3 & R4) & E & Big) F1 F2 F3 X Rg. pose proof (proj1 Rg) as Big0. set (P:=dP d) in *. set (h:=dh d) in *.
 assert (W:lin3e28_merge.mwin false P h h (Z.to_N (lin3e772_index.chargeAt P (dc d) mod lin3e774_residue.scale (S (S h))))=true).
 { destruct D as (_ & _ & _ & _ & _ & _ & _ & W & _). rewrite F1,F2,F3 in W. exact W. }
 refine (lin3xu2_enter.windowed_residue P h x (dc d) _ X W).
 pose proof (mZ_pos h) as M0. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as V. rewrite X in V.
 assert (M4:lin3e774_residue.scale (S (S h))=4*mZ h) by (rewrite lin3e774_residue.scaleS;reflexivity).
 assert (MZ:mZ h=4*4^Z.of_nat h) by exact (mZ_4 h).
 destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(lia)) as [v Sv].
 unfold lin3e269_middle.powZ in *. split;[lia|].
 exists (4*T+20),(q-x/mZ h-8*v). unfold lin3e774_residue.marginSize. change (lin3e774_residue.scale h) with (4^Z.of_nat h).
 split;[|repeat split;lia].
 pose proof (lin3h78_wide.ap_form _ Rg) as A8. change (4^Z.of_nat P) with (lin3e774_residue.scale P) in A8.
 unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. rewrite M4. rewrite A8,Sv,M4 in E. rewrite Sv,M4. lia.
Qed.
Theorem row_windowed k j x : (7<=k)%nat -> (j+4<=k)%nat -> x mod mZ (dh (rD k j))=dc (rD k j) -> lin3xu2_seed.windowed (dP (rD k j)) (dh (rD k j)) x.
Proof.
 intros K J X. destruct (row_flags k j) as (A & B & C).
 exact (seeded_window _ x (proj1 (lin3xu0_row.row_is k j K J)) (row_seeded k j K J) A B C X (proj1 (lin3xu0_row.row_reg k j K J))).
Qed.
