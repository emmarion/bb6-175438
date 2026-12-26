(* lin3ya0_z_xh4_wide: lin3xh4_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x32_frame lin3xs6_z_x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3ya0_z_xe5_level lin3xg2_root lin3ya0_z_xg2_root lin3xg2_wide lin3ya0_z_xg2_wide lin3xg3_wide lin3ya0_z_xg3_wide lin3xh4_pass lin3ya0_z_xh4_pass.
From L3 Require Import lin3xg2_level lin3ya0_z_xg2_level lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_dates lin3ya0_z_xg2_dates.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xh4_wide.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Any.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Hypothesis Root : rootSound root.
Definition shortG (N:nat) (r:LineLevel) : bool := match lS r with
 | MergeShort | MergeFull => lin3ya0_z_xh4_pass.shortT2 (level N) (lQ r) &&& baseG tab root N r | _ => false end.
Theorem shortG_level : levelSound shortG.
Proof.
 intros N r src dst0 Start Run En H. unfold shortG in H.
 assert (E:(lS r=MergeShort \/ lS r=MergeFull) /\ lin3ya0_z_xh4_pass.shortT2 (level N) (lQ r)=true /\ baseG tab root N r=true).
 { destruct (lS r);try discriminate H;apply lazy_and in H;tauto. }
 destruct E as (ES & B & T). destruct (facts_n tab root N r T) as (Tu & K9 & K41).
 destruct (lin3ya0_z_xh4_pass.pass_short2 N (lQ r) K9 Tu K41 B) as (Pa & Near).
 refine (line_pass tab root Tab Root N r src dst0 Start Run En _ _ T _ _ Pa Near);intro F;rewrite F in ES;destruct ES;discriminate.
Qed.
End Any.
Definition shortLine : nat -> LineLevel -> bool := shortG (onRow rowsD) lin3ya0_z_xe5_level.rootT32.
Definition shortLineF : nat -> LineLevel -> bool := shortG (onRow rowsDF) lin3ya0_z_xe5_level.rootT32.
Theorem shortLine_eq N r : shortLineF N r=shortLine N r.
Proof. unfold shortLineF,shortLine,shortG,baseG,onRow,rowsDF,rowsD. rewrite nums_eqD. reflexivity. Qed.
Theorem shortLine_level : levelSound shortLine.
Proof. exact (shortG_level _ _ tableD_sound lin3ya0_z_xg2_root.root32_sound). Qed.
End WidthS.
