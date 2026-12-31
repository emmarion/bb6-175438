(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e37_to_e127_toti c7_to_e531_head e38_to_e239_charge e39_to_w48_pow e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.

Module lin3e270_complete.
Import lin3e9_unit lin3e9_inv lin3e38_lvl lin3e39_inst lin3e267_law lin3e267_class lin3e269_high lin3e270_range.
Local Open Scope Z_scope.
Local Opaque target PL AP.
(* The class c+w leaves target - 4, so c leaves target + w - 4. *)
Theorem shifted_window ka i h c w :
 (3<=ka)%nat -> (2<=h<=PL ka 1)%nat ->
 (16|w) -> 0<=w -> 16*(target ka i+w)<=mZ h -> (c+w) mod mZ h=residue ka h i ->
 windows ka i h c.
Proof.
 intros K H D W0 B C. exists (target ka i+w-4). pose proof (sizes_grow ka i) as G. pose proof (proj1 (target_room ka i K)) as L.
 split;[lia|]. split;[exact (target_amount ka i h w K D W0 ltac:(lia))|]. split;[lia|].
 destruct (small_residue ka h i K (proj2 H)) as [q Q].
 pose proof (Z.div_mod (c+w) (mZ h) ltac:(pose proof (mZ_pos h);lia)) as M. rewrite C in M.
 assert (R:residue ka h i mod 4=3) by (unfold residue;rewrite mod_mZ_4;exact (cT_mod4 ka K i)).
 assert (C4:c mod 4=3) by (destruct D as [d ->];rewrite mZ_4 in M;clear - M R;lia).
 rewrite C4. exists (q-(c+w)/mZ h). rewrite Z.mul_sub_distr_r,(Z.mul_comm (_/_)). clear - M Q. lia.
Qed.
Theorem higher_windows ka i :
 (3<=ka)%nat -> (span ka i<=PL ka 1)%nat ->
 windows ka i (span ka i) (residue ka (span ka i) i).
Proof.
 intros K U. pose proof (proj2 (target_bounds ka i K)) as R.
 apply (shifted_window ka i (span ka i) _ 0 K ltac:(unfold span in *;lia) (Z.divide_0_r _)).
 - lia.
 - rewrite mZ_4. unfold lin3e269_middle.powZ in R. lia.
 - rewrite Z.add_0_r. unfold residue. apply Z.mod_mod. pose proof (mZ_pos (span ka i));lia.
Qed.
End lin3e270_complete.

Module lin3e255_tick.
Import lin3e41_tow lin3e267_class lin3e270_complete lin3e38_k2 lin3e38_lvl.
Local Open Scope nat_scope.
Definition root ka := mkLd ka 0.
(* The root's own window is the entry zero of the same table. *)
Lemma root_windows ka : 3<=ka -> windows ka 0 (ka+5) (c2K ka).
Proof.
 intro K. pose proof (lin3e38_win.P2_ka ka K : 4*ka+30<=PL ka 1) as P.
 refine (higher_windows ka 0 K _);change (span ka 0) with (ka+5);lia.
Qed.
Lemma root_ok ka : 3<=ka -> LvD (root ka).
Proof. intro K. exact (valid_window ka 0 _ _ K (root_windows ka K)). Qed.
End lin3e255_tick.
