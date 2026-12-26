(* lin3ya0_z_xr3_fast: lin3xr3_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xp0_reg lin3ya0_z_xp0_reg lin3xp1_reg lin3ya0_z_xp1_reg lin3xp7_reg lin3ya0_z_xp7_reg lin3xp1_fastgen lin3ya0_z_xp1_fastgen lin3xp7_fastgen lin3ya0_z_xp7_fastgen lin3xp0_fast lin3ya0_z_xp0_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3ya0_z_xh0_reg lin3xr3_reg lin3ya0_z_xr3_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xr3_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR7q (n0 z:nat) (t:anyLevel) : bool :=
 match t with
 | Reg r => if lin3ya0_z_xp7_fastgen.q_xp7_reg_highGoneT n0 z r then true else if lin3ya0_z_xp1_fastgen.q_xp1_reg_oneAnyR n0 z r then true else lin3ya0_z_xp0_fast.allR6q n0 z t
 | _ => lin3ya0_z_xp0_fast.allR6q n0 z t end.
Theorem allR7_eq n0 z t : allR7q n0 z t=allR7 n0 z t.
Proof.
 change (allR7 n0 z t) with (lin3ya0_z_xp7_reg.goneOver (lin3ya0_z_xp1_reg.oneAnyOver lin3ya0_z_xp0_reg.allR6) n0 z t). unfold allR7q,lin3ya0_z_xp7_reg.goneOver,lin3ya0_z_xp1_reg.oneAnyOver.
 destruct t as [r|r|r];rewrite ?lin3ya0_z_xp7_fastgen.q_xp7_reg_highGoneT_ok,?lin3ya0_z_xp1_fastgen.q_xp1_reg_oneAnyR_ok,?lin3ya0_z_xp0_fast.allR6_eq;reflexivity.
Qed.
End WidthS.
