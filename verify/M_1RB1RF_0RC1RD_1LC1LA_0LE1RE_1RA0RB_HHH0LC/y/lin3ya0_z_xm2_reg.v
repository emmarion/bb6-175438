(* lin3ya0_z_xm2_reg: lin3xm2_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xd8_reg lin3ya0_z_xd8_reg lin3xg0_reg lin3ya0_z_xg0_reg lin3xi9_reg lin3ya0_z_xi9_reg lin3xi2_reg lin3ya0_z_xi2_reg lin3xi2_pass lin3xs6_z_xi2_pass lin3xh0_reg lin3ya0_z_xh0_reg lin3xh1_reg lin3ya0_z_xh1_reg lin3xj5_kid lin3ya0_z_xj5_kid lin3xk0_kid lin3ya0_z_xk0_kid lin3y04_level lin3xs6_z_y04_level lin3xe2_reg lin3ya0_z_xe2_reg lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level.
From L3 Require Import lin3xh0_reg lin3ya0_z_xh0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xm2_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR3 (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0 then lin3ya0_z_xk0_kid.allC n0 z t
 else match t with Reg r => if lin3ya0_z_xi2_reg.zeroLevelT n0 z r then true else lin3ya0_z_xk0_kid.allC n0 z t | _ => lin3ya0_z_xk0_kid.allC n0 z t end.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem all_levelR3 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR3 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allR3 in H. rewrite (proj2 (Nat.eqb_neq _ _) M) in H. destruct t as [r|r|r];try exact (lin3ya0_z_xk0_kid.allC_level n0 z _ src Start Nx H M).
 destruct (lin3ya0_z_xi2_reg.zeroLevelT n0 z r) eqn:E;[exact (lin3ya0_z_xi2_reg.zero_level n0 z r src Start Nx E)|exact (lin3ya0_z_xk0_kid.allC_level n0 z _ src Start Nx H M)].
Qed.
Theorem all_lineR3 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR3 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof. intros Start Nx H M. unfold allR3 in H. rewrite (proj2 (Nat.eqb_eq _ _) M) in H. exact (lin3ya0_z_xk0_kid.allC_line n0 z t src Start Nx H M). Qed.
End WidthS.
