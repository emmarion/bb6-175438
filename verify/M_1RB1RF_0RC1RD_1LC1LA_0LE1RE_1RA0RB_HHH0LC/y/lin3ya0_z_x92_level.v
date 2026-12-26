(* lin3ya0_z_x92_level: lin3x92_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e27_geo lin3i20_start lin3i22_rear lin3v05_end lin3x92_step lin3ya0_z_x92_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3x92_level.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition tollT (k:nat) (Q:Z) : bool := geT k Q tollC tollA.
Definition regT5 (n0 z:nat) (r:RegLevel) : bool := modT (level (S n0)) 3 &&& kindT5 r &&& tollT (level (S n0)) (gQ r) &&& commonT n0 z r.
Theorem fold_lift_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> regT5 n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold regT5 in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & Tt).
 apply both in H. destruct H as (M & B). apply Nat.eqb_eq in M.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=level (S n0)) by (clear - Kz;lia).
 unfold tollT in Tt. apply (ge_ok (level (S n0)) (gQ r) K ltac:(clear - VQ Cq3;lia)) in Tt;[|vm_compute;discriminate|vm_compute;discriminate].
 rewrite <-VQ,Nat2Z.id in Tt. unfold tollA,tollC in Tt.
 unfold kindT5 in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B. cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (lin3ya0_z_x92_step.fold_lift_zero_step n0 z src _ _ _ _ _ _ Kz M Z1 (cap_ok z Zb) SP Tt RP (even_date _ r V B) Big P EX EF Rw Fl Start Nx).
Qed.
End WidthS.
