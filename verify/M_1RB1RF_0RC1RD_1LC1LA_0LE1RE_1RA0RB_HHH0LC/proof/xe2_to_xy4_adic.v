(* 1 former files, each a module of its old name. *)
From L3 Require Import f57_to_xw7_clock e110_to_e766_turn e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e516_to_e581_gate e556_to_i44_tape
 e702_to_xd9_head e774_to_e775_base e774_to_xu9_res e9_to_e16_pi ex6_to_ex6_wave.
From L3 Require lin3e516_digit lin3e9_inv.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw4_res.
(* Every price in the row's residue class gives a valid starting
   window for the shorter child, whichever caller supplied it. *)
Import lin3e9_unit lin3e9_inv lin3e41_tow lin3e38_lvl lin3e270_range.
Local Opaque mZ PL AP lin3e267_law.target.
Definition seeds d := forall x,(x mod mZ (dh d)=dc d)%Z ->
 lin3xu2_seed.apart (dP d) (dh d) x.
Lemma window_width P h x : lin3xu2_seed.apart P h x -> 2<=h /\ 3*h+4<=P.
Proof.
 intro D. exact (conj (lin3xu9_cast.digits_h _ _ _ D) (proj1 D)).
Qed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
(* The rows of a level form one table: the root is the entry 0, and
   row j above it the entry S j. *)
Notation tier := lin3e41_tow.mkLd.
Theorem tier_seeds k i : 4<=k -> i+3<=k -> seeds (tier k i).
Proof.
 intros K I. destruct (lin3ex6_wave.tower_descriptor k i ltac:(lia) ltac:(lia)) as (_ & Wide).
 destruct (lin3ex6_wave.widths_all k i ltac:(lia) ltac:(lia)) as (_ & A & B).
 unfold lin3e581_range.childH in A,B.
 destruct (target_bounds k i ltac:(lia)) as (H & R). pose proof (proj1 (lin3e269_high.target_room k i ltac:(lia))) as Big.
 destruct (lin3e267_law.small_residue k (span k i) i ltac:(lia) ltac:(lia)) as [q Q].
 assert (Ev:(2 | lin3e267_law.target k i)) by (apply Z.mod_divide;[lia|];pose proof (lin3e269_high.target_16 k i) as M;clear - M;destruct i as [|[|i]];lia).
 intros x X. pose proof (proj1 (proj1 Wide)) as P1.
 unfold lin3e269_middle.powZ in R. change (PL k (S i)) with (dP (tier k i)) in *. change (span k i) with (dh (tier k i)) in *.
 apply (lin3v04_base.class_apart _ _ (dc (tier k i)) (lin3e267_law.target k i) q x (proj1 Wide) H);[| | |exact Ev|exact Q|exact X];rewrite ?lin3e774_residue.scaleS;unfold lin3e774_residue.marginSize,lin3e774_residue.scale;(clear - R P1 Big;lia).
Qed.
(* From its first late date on every entry is ready for its return. *)
Theorem tier_ready k i r u : 4<=k -> i+4<=k -> lin3xw7_clock.dateOK k i u ->
 lin3e729_row.readyRow (tier k i) r u.
Proof.
 intros K I Date. destruct (lin3ex6_wave.widths_all k i ltac:(lia) ltac:(lia)) as (_ & A & _). unfold lin3e581_range.childH in A.
 split;[exact (lin3e669_origin.turn_rate i)|]. split;[exact (lin3e669_origin.table_rapid k i ltac:(lia))|].
 split;[exact (proj2 (lin3ex6_wave.tower_descriptor k i ltac:(lia) ltac:(lia)))|].
 apply (lin3e695_turn.marked_age _ r u i (proj1 (lin3ex6_wave.tower_descriptor k i ltac:(lia) ltac:(lia))));[|reflexivity|].
 - intro x. exact (proj1 (lin3e516_digit.tower_class k i (span k i) x ltac:(lia) ltac:(lia))).
 - apply (lin3xw7_clock.age k i u _ I);[change (span k i<=4*k+20);unfold span;lia|exact Date].
Qed.
End lin3xw4_res.
