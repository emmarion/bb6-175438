(* 3 former files, each a module of its old name. *)
From L3 Require lin3w11_mass lin3e516_digit.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d0_to_e18_cycle e110_to_e766_turn e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e28_to_e28_merge e311_to_e525_entry e318_to_i23_rows
 e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e516_to_e581_gate e556_to_i44_tape e573_to_e601_four e702_to_xd9_head e702_to_xu6_ser
 e726_to_xu2_inst e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e9_to_e16_pi ex6_to_ex6_wave.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xe2_row.
(* Which front reads an odd slot. *)
Definition lowFront (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then lin3f27_link.FV else lin3f27_link.F1.
End lin3xe2_row.

Module lin3xu0_row.
(* Row j starts with row two at j = 0. The same descriptor, value,
   date and deadline cover the early rows and the later profiles.
   The row and price laws below hide those cases from the reader. *)
Import lin3e20_zone lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Notation rD := lin3e588_cost.rD.
Notation rR := lin3e588_cost.rR.
Definition rM k := lin3e653_start.dueAt k 1%Z (finalK k).
Theorem row_account k j : j+4<=k ->
 lin3w11_rows.account k (lin3e549_second.basePrice k) j (rD k j) (rR k j).
Proof.
 intro J. exact (lin3w11_rows.row_account k _ j (rD k j) _ _ eq_refl eq_refl (lin3e648_mark.inward false k j J)).
Qed.
End lin3xu0_row.

Module lin3xw4_res.
(* Every price in the row's residue class gives a valid starting
   window for the shorter child, whichever caller supplied it. *)
Import List lin3e9_unit lin3e9_inv lin3e41_tow lin3e38_lvl lin3e267_class lin3e270_range.
Local Notation rD := lin3xu0_row.rD.
Local Notation target := lin3e267_law.target.
Local Notation room := lin3e270_range.room.
Local Opaque mZ PL AP lin3e267_law.target.
Definition seeds d := forall x,(x mod mZ (dh d)=dc d)%Z ->
 lin3xu2_seed.windowed (dP d) (dh d) x.
Lemma window_width P h x : lin3xu2_seed.windowed P h x -> 2<=h /\ 3*h+4<=P.
Proof.
 intros [D _]. exact (conj (lin3xu9_cast.digits_h _ _ _ D) (proj1 D)).
Qed.
Local Open Scope Z_scope.
Lemma seeded_window P h c T q x :
 lin3e38_sz.RegSz P -> (3*h+4<=P)%nat -> room P h T -> 3*Z.of_nat P<=T ->
 AP P-(c-3)=T+q*mZ h ->
 lin3e28_merge.mwin false P h h (Z.to_N (lin3e772_index.chargeAt P c mod lin3e774_residue.scale (S (S h))))=true ->
 x mod mZ h=c -> lin3xu2_seed.windowed P h x.
Proof.
 intros Rg S3 (R1 & R2 & R3 & R4) Big E W X. pose proof (proj1 Rg) as Big0.
 refine (lin3xu2_enter.windowed_residue P h x c _ X W).
 pose proof (mZ_pos h) as M0. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as V. rewrite X in V.
 assert (M4:lin3e774_residue.scale (S (S h))=4*mZ h) by (rewrite lin3e774_residue.scaleS;reflexivity).
 assert (MZ:mZ h=4*4^Z.of_nat h) by exact (mZ_4 h).
 destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(clear - Big0 M0 P S3 h;lia)) as [v Sv].
 unfold lin3e269_middle.powZ in *. split;[lia|].
 exists (4*T+20),(q-x/mZ h-8*v). unfold lin3e774_residue.marginSize. change (lin3e774_residue.scale h) with (4^Z.of_nat h).
 split;[|repeat split;(clear - Big Big0 E M0 M4 MZ P R2 R4 X h;lia)].
 pose proof (lin3h78_wide.ap_form _ Rg) as A8. change (4^Z.of_nat P) with (lin3e774_residue.scale P) in A8.
 unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. rewrite M4. rewrite A8,Sv,M4 in E. rewrite Sv,M4. clear - Big Big0 E M0 M4 MZ P R2 R4 X h;lia.
Qed.
Local Open Scope nat_scope.
(* Every stack uses the same layout at a given level and row. *)
Definition layout k j d :=
 dlam d=lin3e39_inst.lamT (S j) /\ dkap d=lin3e39_inst.kapT k (S j) /\
 dP d=lin3e38_lvl.PL k (S (S j)) /\ dM d=lin3e586_gain.ceiling (lin3e38_lvl.PL k (S (S j))) /\
 dh d<=4*k+20 /\ lin3e318_three.rapid d /\
 seeds d /\ lin3e695_drop.linedUp d /\ lin3e695_turn.compatible d.

Theorem row_layout k j : j+4<=k -> layout k j (rD k j).
Proof.
 intro J. destruct (lin3ex6_wave.tower_descriptor k j ltac:(lia) ltac:(lia)) as (D & Wide).
 unfold layout.
 do 4 (split;[reflexivity|]). split;[change (span k j<=4*k+20);unfold span;lia|].
 split;[apply (lin3e669_origin.level_rapid k (S j));[lia|reflexivity..]|].
 destruct (lin3ex6_wave.widths_all k j ltac:(lia) ltac:(lia)) as (_ & A & B).
 unfold lin3e581_range.childH in A,B.
 destruct (target_bounds k j ltac:(lia)) as (R & H & Big).
 destruct (lin3e267_law.small_residue k (span k j) j ltac:(lia) ltac:(lia) ltac:(lia)) as [q Q].
 split.
 - intros x X. destruct D as (_ & _ & _ & _ & _ & _ & _ & W & _).
   exact (seeded_window _ _ _ _ q x (proj1 Wide) H R Big Q W X).
 - split.
   2:{ intro x. exact (proj1 (lin3e516_digit.tower_class k (S j) (span k j) x ltac:(lia) ltac:(lia))). }
   split;[exact Wide|]. split;[change (1<=span k j);unfold span;lia|].
   exists (target k j),q. exact (conj R Q).
Qed.
End lin3xw4_res.
