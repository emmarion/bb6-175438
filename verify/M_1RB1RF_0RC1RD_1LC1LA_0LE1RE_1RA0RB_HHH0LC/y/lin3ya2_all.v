From Coq Require Import Arith.
From L3 Require lin3e221_loop lin3xd8_reg lin3xe2_reg lin3xi2_reg lin3xk0_kid lin3xj5_kid lin3xm2_reg lin3xm8_reg lin3xn0_reg lin3xo1_reg lin3xp0_reg lin3xp1_reg lin3xp7_reg lin3xq3_reg lin3xt5_reg lin3xt5_regs lin3ya2_reg0 lin3ya2_reg lin3y04_level.
From L3 Require Import lin3e221_loop lin3xh0_reg.
Import lin3xt5_regs.
Local Open Scope nat_scope.
(* lin3ya2_all: the merged regular / child checkers allR2 .. allR7 with the row tests in logarithms, each EQUAL to the old one for all arguments; one branch in front of the next, as in the old definitions.
   The Old branch (levels below 98, narrower numbers) is left as it is. *)
Definition allR2N (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if n_xh0_reg_newK n0 z r then true else lin3xt5_reg.n_xd8_reg_allR n0 z r | Old r => oldKid n0 z r | Uni _ => false end
 else match t with Reg r => if n_xh0_reg_newR n0 z r then true else lin3xt5_reg.n_xd8_reg_allR n0 z r | Old r => lin3y04_level.regT n0 z r | Uni r => lin3ya2_reg.v_xe2_reg_uniLevelT n0 z r end.
Theorem allR2_eq n0 z t : allR2N n0 z t=allR2 n0 z t.
Proof. unfold allR2N,allR2. destruct t as [r|r|r];rewrite ?n_xh0_reg_newK_ok,?n_xh0_reg_newR_ok,?lin3xt5_reg.n_xd8_reg_allR_ok,?lin3ya2_reg.v_xe2_reg_uniLevelT_ok;reflexivity. Qed.
Definition allCN (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if n_xk0_kid_kidL n0 z r then true else if n_xj5_kid_kidH n0 z r then true else allR2N n0 z t | _ => allR2N n0 z t end
 else allR2N n0 z t.
Theorem allC_eq n0 z t : allCN n0 z t=lin3xk0_kid.allC n0 z t.
Proof. unfold allCN,lin3xk0_kid.allC. destruct t as [r|r|r];rewrite ?n_xk0_kid_kidL_ok,?n_xj5_kid_kidH_ok,?allR2_eq;reflexivity. Qed.
Definition allR3N (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0 then allCN n0 z t
 else match t with Reg r => if n_xi2_reg_zeroLevelT n0 z r then true else allCN n0 z t | _ => allCN n0 z t end.
Theorem allR3_eq n0 z t : allR3N n0 z t=lin3xm2_reg.allR3 n0 z t.
Proof. unfold allR3N,lin3xm2_reg.allR3. destruct t as [r|r|r];rewrite ?n_xi2_reg_zeroLevelT_ok,?allC_eq;reflexivity. Qed.
Definition over (new:nat->nat->lin3y03_level.RegLevel->bool) (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if new n0 z r then true else old n0 z t | _ => old n0 z t end.
Definition allTLN := over n_xm8_reg_twoLeanR allR3N.
Theorem allTL_eq n0 z t : allTLN n0 z t=lin3xm8_reg.allTL n0 z t. Proof. unfold allTLN,lin3xm8_reg.allTL,lin3xm8_reg.twoLeanOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xm8_reg_twoLeanR_ok,?allR3_eq;reflexivity. Qed.
Definition allR4N := over n_xn0_reg_leanF allR3N.
Theorem allR4_eq n0 z t : allR4N n0 z t=lin3xn0_reg.allR4 n0 z t. Proof. unfold allR4N,lin3xn0_reg.allR4,lin3xn0_reg.leanOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xn0_reg_leanF_ok,?allR3_eq;reflexivity. Qed.
Definition allR5N := over n_xm8_reg_twoLeanR allR4N.
Theorem allR5_eq n0 z t : allR5N n0 z t=lin3xo1_reg.allR5 n0 z t. Proof. unfold allR5N,lin3xo1_reg.allR5,lin3xm8_reg.twoLeanOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xm8_reg_twoLeanR_ok,?allR4_eq;reflexivity. Qed.
Definition allR6N := over n_xp0_reg_threeWideR allR5N.
Theorem allR6_eq n0 z t : allR6N n0 z t=lin3xp0_reg.allR6 n0 z t. Proof. unfold allR6N,lin3xp0_reg.allR6,lin3xp0_reg.threeOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xp0_reg_threeWideR_ok,?allR5_eq;reflexivity. Qed.
Definition allO1N := over n_xp1_reg_oneAnyR allR5N.
Theorem allO1_eq n0 z t : allO1N n0 z t=lin3xp1_reg.allO1 n0 z t. Proof. unfold allO1N,lin3xp1_reg.allO1,lin3xp1_reg.oneAnyOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xp1_reg_oneAnyR_ok,?allR5_eq;reflexivity. Qed.
Definition allG6N := over n_xp7_reg_highGoneT allR5N.
Theorem allG6_eq n0 z t : allG6N n0 z t=lin3xp7_reg.allR6 n0 z t. Proof. unfold allG6N,lin3xp7_reg.allR6,lin3xp7_reg.goneOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xp7_reg_highGoneT_ok,?allR5_eq;reflexivity. Qed.
Definition allR7N := over n_xq3_reg_kidZ allR6N.
Theorem allR7_eq n0 z t : allR7N n0 z t=lin3xq3_reg.allR7 n0 z t. Proof. unfold allR7N,lin3xq3_reg.allR7,lin3xq3_reg.zeroOver. destruct t as [r|r|r];cbn [over];rewrite ?n_xq3_reg_kidZ_ok,?allR6_eq;reflexivity. Qed.
