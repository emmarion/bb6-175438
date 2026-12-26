(* lin3ya0_z_xg3_wide: lin3xg3_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import List Arith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3xg3_level lin3ya0_z_xg3_level lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_wide lin3ya0_z_xg2_wide lin3xf2_level.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg3_wide.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition lineSW (N:nat) (r:LineLevel) : bool := if lin3ya0_z_xg3_level.lineS N r then true else lin3ya0_z_xg2_wide.lineWide N r.
Theorem lineSW_level : lin3ya0_z_xg2_branch.levelSound lineSW.
Proof.
 intros N r src dst0 Start Run En H. unfold lineSW in H. destruct (lin3ya0_z_xg3_level.lineS N r) eqn:E;[exact (lin3ya0_z_xg3_level.lineS_level N r src dst0 Start Run En E)|].
 exact (lin3ya0_z_xg2_wide.lineWide_level N r src dst0 Start Run En H).
Qed.
End WidthS.
