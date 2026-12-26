From Coq Require Import Arith List ZArith.
From L3 Require lin3xg8_reg lin3xg8_fast lin3xh0_fastgen.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xh0_line.
Local Open Scope nat_scope.
(* lin3xh0_fast: the fast forms of allR2 and allL2 (powers of lin3xg8), EQUAL to them for all arguments.
   The Old branch (tests of the old 192-bit side, arithmetic of lin3w08_pow) has no fast form and is left as it is. *)
Definition allR2q (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if lin3xh0_fastgen.q_xh0_reg_newK n0 z r then true else lin3xg8_fast.allRq n0 z r | Old r => oldKid n0 z r | Uni _ => false end
 else match t with Reg r => if lin3xh0_fastgen.q_xh0_reg_newR n0 z r then true else lin3xg8_fast.allRq n0 z r | Old r => lin3y04_level.regT n0 z r | Uni r => lin3xg8_fast.uniLevelTq n0 z r end.
Theorem allR2_eq n0 z t : allR2q n0 z t=allR2 n0 z t.
Proof. unfold allR2q,allR2. destruct t as [r|r|r];rewrite ?lin3xh0_fastgen.q_xh0_reg_newK_ok,?lin3xh0_fastgen.q_xh0_reg_newR_ok,?lin3xg8_fast.allR_eq,?lin3xg8_fast.uniLevelT_eq;reflexivity. Qed.
Theorem allR2_by n0 z t : allR2q n0 z t=true -> allR2 n0 z t=true. Proof. rewrite allR2_eq. exact (fun H=>H). Qed.
Definition allL2q (N:nat) (t:anyLine) : bool := match t with Line r => lin3xh0_fastgen.q_xh0_line_lineAny N r | Occ r => lin3xh0_fastgen.q_exe_occ_levelF N r end.
Theorem allL2_eq N t : allL2q N t=allL2 N t.
Proof. unfold allL2q,allL2. destruct t as [r|r];[apply lin3xh0_fastgen.q_xh0_line_lineAny_ok|apply lin3xh0_fastgen.q_exe_occ_levelF_ok]. Qed.
Theorem allL2_by N t : allL2q N t=true -> allL2 N t=true. Proof. rewrite allL2_eq. exact (fun H=>H). Qed.
