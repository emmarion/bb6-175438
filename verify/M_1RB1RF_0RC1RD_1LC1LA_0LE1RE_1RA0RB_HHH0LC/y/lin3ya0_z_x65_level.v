(* lin3ya0_z_x65_level: lin3x65_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x65_wide lin3ya0_z_x65_wide.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3x65_level.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition regT3 (n0 z:nat) (r:RegLevel) : bool := modT (level (S n0)) 3 &&& kindT3 r &&& commonT n0 z r.
Theorem fold_wide_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> regT3 n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold regT3 in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (M & B). apply Nat.eqb_eq in M.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 unfold kindT3 in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B. cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (lin3ya0_z_x65_wide.fold_wide_first_step n0 z src _ _ _ _ _ _ Kz M Z1 (cap_ok z Zb) SP RP (even_date _ r V B) Big P EX EF Rw Fl Start Nx).
Qed.
End WidthS.
