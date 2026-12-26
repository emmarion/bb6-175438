(* lin3ya0_z_xh0_fast: lin3xh0_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xg8_reg lin3ya0_z_xg8_reg lin3xg8_fast lin3ya0_z_xg8_fast lin3xh0_fastgen lin3ya0_z_xh0_fastgen.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3ya0_z_xh0_reg lin3xh0_line lin3ya0_z_xh0_line.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xh0_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR2q (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if lin3ya0_z_xh0_fastgen.q_xh0_reg_newK n0 z r then true else lin3ya0_z_xg8_fast.allRq n0 z r | Old r => oldKid n0 z r | Uni _ => false end
 else match t with Reg r => if lin3ya0_z_xh0_fastgen.q_xh0_reg_newR n0 z r then true else lin3ya0_z_xg8_fast.allRq n0 z r | Old r => lin3xs6_z_y04_level.regT n0 z r | Uni r => lin3ya0_z_xg8_fast.uniLevelTq n0 z r end.
Theorem allR2_eq n0 z t : allR2q n0 z t=allR2 n0 z t.
Proof. unfold allR2q,allR2. destruct t as [r|r|r];rewrite ?lin3ya0_z_xh0_fastgen.q_xh0_reg_newK_ok,?lin3ya0_z_xh0_fastgen.q_xh0_reg_newR_ok,?lin3ya0_z_xg8_fast.allR_eq,?lin3ya0_z_xg8_fast.uniLevelT_eq;reflexivity. Qed.
Definition allL2q (N:nat) (t:anyLine) : bool := match t with Line r => lin3ya0_z_xh0_fastgen.q_xh0_line_lineAny N r | Occ r => lin3ya0_z_xh0_fastgen.q_exe_occ_levelF N r end.
Theorem allL2_eq N t : allL2q N t=allL2 N t.
Proof. unfold allL2q,allL2. destruct t as [r|r];[apply lin3ya0_z_xh0_fastgen.q_xh0_line_lineAny_ok|apply lin3ya0_z_xh0_fastgen.q_exe_occ_levelF_ok]. Qed.
End WidthS.
