(* lin3ya0_z_xs3_fast: lin3xs3_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xq3_reg lin3ya0_z_xq3_reg lin3xq9_reg lin3ya0_z_xq9_reg lin3xr3_reg lin3ya0_z_xr3_reg lin3xq3_fastgen lin3ya0_z_xq3_fastgen lin3xq9_fastgen lin3ya0_z_xq9_fastgen lin3xr3_fast lin3ya0_z_xr3_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3ya0_z_xh0_reg lin3xs3_reg lin3ya0_z_xs3_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xs3_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR9q (n0 z:nat) (t:anyLevel) : bool :=
 match t with
 | Reg r => if lin3ya0_z_xq3_fastgen.q_xq3_reg_kidZ n0 z r then true else if lin3ya0_z_xq9_fastgen.q_xq9_reg_foldWideR n0 z r then true else lin3ya0_z_xr3_fast.allR7q n0 z t
 | _ => lin3ya0_z_xr3_fast.allR7q n0 z t end.
Theorem allR9_eq n0 z t : allR9q n0 z t=allR9 n0 z t.
Proof.
 unfold allR9q,allR9,lin3ya0_z_xq3_reg.zeroOver,lin3ya0_z_xq9_reg.foldOver.
 destruct t as [r|r|r];rewrite ?lin3ya0_z_xq3_fastgen.q_xq3_reg_kidZ_ok,?lin3ya0_z_xq9_fastgen.q_xq9_reg_foldWideR_ok,?lin3ya0_z_xr3_fast.allR7_eq;reflexivity.
Qed.
Theorem allR9_by n0 z t : allR9q n0 z t=true -> allR9 n0 z t=true. Proof. rewrite allR9_eq. exact (fun H=>H). Qed.
End WidthS.
