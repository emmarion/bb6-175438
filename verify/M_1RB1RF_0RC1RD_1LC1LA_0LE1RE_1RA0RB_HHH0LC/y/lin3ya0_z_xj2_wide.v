(* lin3ya0_z_xj2_wide: lin3xj2_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x32_frame lin3xs6_z_x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3ya0_z_xe5_level lin3xg2_root lin3ya0_z_xg2_root lin3xg2_wide lin3ya0_z_xg2_wide lin3xg3_wide lin3ya0_z_xg3_wide lin3xh4_wide lin3ya0_z_xh4_wide lin3xe1_wire lin3xj2_pass lin3ya0_z_xj2_pass.
From L3 Require Import lin3xg2_level lin3ya0_z_xg2_level lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_dates lin3ya0_z_xg2_dates.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xj2_wide.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Any.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Hypothesis Root : rootSound root.
Definition fourLeanG (N:nat) (r:LineLevel) : bool := match lS r with
 | CrossFour => lin3ya0_z_xj2_pass.fourLeanT (level N) (lQ r) &&& baseG tab root N (lin3xe1_wire.asPass r) | _ => false end.
Theorem fourLeanG_level : levelSound fourLeanG.
Proof.
 intros N r src dst0 Start Run En H. unfold fourLeanG in H.
 assert (E:lin3ya0_z_xj2_pass.fourLeanT (level N) (lQ r)=true /\ baseG tab root N (lin3xe1_wire.asPass r)=true).
 { destruct (lS r);try discriminate H;apply lazy_and in H;exact H. }
 destruct E as (B & T). destruct (facts_n tab root N _ T) as (Tu & K9 & K41). cbn [lin3xe1_wire.asPass lQ] in Tu.
 refine (line_pass tab root Tab Root N (lin3xe1_wire.asPass r) src dst0 Start Run En _ _ T ltac:(discriminate) ltac:(discriminate) (lin3ya0_z_xj2_pass.pass_lean N (lQ r) K9 Tu K41 B) _).
 rewrite (lin3xe1_wire.size_four _ K9 K41). enough (A8:forall x,x<=S x<=x+8) by exact (A8 (lin3x07_short.qeShort N)). clear. intro. lia.
Qed.
End Any.
Definition leanLine : nat -> LineLevel -> bool := fourLeanG (onRow rowsD) lin3ya0_z_xe5_level.rootT32.
Definition leanLineF : nat -> LineLevel -> bool := fourLeanG (onRow rowsDF) lin3ya0_z_xe5_level.rootT32.
Theorem leanLine_eq N r : leanLineF N r=leanLine N r.
Proof. unfold leanLineF,leanLine,fourLeanG,baseG,onRow,rowsDF,rowsD. rewrite nums_eqD. reflexivity. Qed.
Theorem leanLine_level : levelSound leanLine.
Proof. exact (fourLeanG_level _ _ tableD_sound lin3ya0_z_xg2_root.root32_sound). Qed.
Definition leanOver (old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if leanLine N r then true else old N r.
Theorem leanOver_level old : levelSound old -> levelSound (leanOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold leanOver in H. destruct (leanLine N r) eqn:E;[exact (leanLine_level N r src dst0 Start Run En E)|].
 exact (Old N r src dst0 Start Run En H).
Qed.
End WidthS.
