(* two early line checkers (levels 117 and 125) with their row loops in base-two logarithms; imports nothing that reaches a level file above 98 *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3xb7_cap lin3xf3_level lin3xb7_level lin3xd0_level lin3w48_linefast lin3w48_c_y01h_level.
From L3 Require Import lin3xg8_line lin3xg8_more lin3xg8_pow lin3xg8_reg.
From L3 Require lin3ya2_lin0.
From L3 Require Import lin3ex6u_base lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base lin3xt5_line lin3ya2_line0.
From L3 Require Import lin3xg8_tac.
Import ListNotations.
Local Open Scope Z_scope.
(* row two crossed: the text of lin3ya2_line, with lin3xb7_cap.capGZ itself in place of its fast copy *)
Section Loops.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Local Notation T0 := (ltv ka X M).
Local Notation high0 := (lin3ya2_line0.high0 ka M X).
Local Notation zero0 := (lin3ya2_line0.zero0 ka M X).
Local Notation around_ok := (lin3ya2_line0.around_ok ka M X hx qx D).
Local Notation top_ok := (lin3ya2_line0.top_ok ka M X D).
Local Notation c2_ok := (lin3ya2_line0.c2_ok ka M c X hx D).
Local Notation topL := (lin3ya2_line0.topL D).
Local Notation around := (lin3ya2_line0.around ka M X hx qx D).
Definition crossE (T:list lent) (u mu:Z) : bool :=
 at_ T 0 (fun l=>highLL pp l (u+1) ((u+1)/2)) &&& at_ T 0 (fun l=>highLL pp l (u+1) ((u+1)/2-2)) &&& lin3xb7_cap.capGZ 3 ka 0 u (u/2) X &&&
 at_ T 0 (fun l=>zeroLL pp l mu) &&& at_ T 0 (fun l=>highLL pp l (mu+1) 0) &&& lin3xb7_cap.capGZ 6 ka 0 (mu+1) 0 X.
Lemma crossE_ok u mu : okL ka X=true -> crossE T0 u mu=true -> lin3xf3_level.crossT ka X u mu=true.
Proof.
 intros O H. unfold crossE in H. unfold lin3xf3_level.crossT. splits H.
 repeat match goal with E:at_ _ 0 (fun l=>highLL _ l _ _)=true |- _ => apply (high0 _ _ O) in E | E:at_ _ 0 (fun l=>zeroLL _ l _)=true |- _ => apply (zero0 _ O) in E end.
 repeat match goal with E:_=true |- _ => rewrite E;clear E end. reflexivity.
Qed.
Definition numsXE : bool := let T:=T0 in if around T (topL T) (crossE T (9+4*hx+qx) m) (cuts2 pp c hx D T) then true else lin3xb7_level.numsXF ka M c X m hx qx D.
Theorem numsXE_ok : numsXE=lin3xb7_level.numsX ka M c X m hx qx D.
Proof.
 unfold numsXE. cbv zeta. rewrite <-lin3xb7_level.nums_x.
 change (lin3xb7_level.numsXF ka M c X m hx qx D) with (lin3xf3_level.numsXF ka M c X m hx qx D).
 apply keep. intro H. exact (around_ok _ _ _ _ _ _ H top_ok (crossE_ok _ _) c2_ok).
Qed.
End Loops.
Ltac eqv rw := eqs rw;repeat (match goal with |- context[match ?x with _ => _ end] => is_var x;destruct x end;eqs rw).
Definition e_rowsX := ltac:(let b:=eval cbv delta [lin3xb7_level.rowsX] in lin3xb7_level.rowsX in let b:=eval pattern lin3xb7_level.numsX in b in match b with ?G _ => let r:=eval cbv beta in (G numsXE) in exact r end).
Lemma e_rowsX_ok (ka M c : nat) (X m hx qx : Z) (D : list Z) (C Q : Z) : e_rowsX ka M c X m hx qx D C Q=lin3xb7_level.rowsX ka M c X m hx qx D C Q.
Proof. unfold e_rowsX,lin3xb7_level.rowsX. cbv zeta. eqv ltac:(rewrite ?numsXE_ok). Qed.
Definition e_tableX := ltac:(let b:=eval cbv delta [lin3xb7_level.tableX] in lin3xb7_level.tableX in let b:=eval pattern lin3xb7_level.rowsX in b in match b with ?G _ => let r:=eval cbv beta in (G e_rowsX) in exact r end).
Lemma e_tableX_ok N r : e_tableX N r=lin3xb7_level.tableX N r.
Proof. unfold e_tableX,lin3xb7_level.tableX. cbv zeta. eqv ltac:(rewrite ?e_rowsX_ok). Qed.
Definition e_rootsX := ltac:(let b:=eval cbv delta [lin3xb7_level.rootsX] in lin3xb7_level.rootsX in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0) in exact r end).
Lemma e_rootsX_ok N r : e_rootsX N r=lin3xb7_level.rootsX N r.
Proof. unfold e_rootsX,lin3xb7_level.rootsX. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok). Qed.
Definition e_baseX := ltac:(let b:=eval cbv delta [lin3xb7_level.baseX] in lin3xb7_level.baseX in let b:=eval pattern lin3xb7_level.rootsX,lin3xb7_level.tableX in b in match b with ?G _ _ => let r:=eval cbv beta in (G e_rootsX e_tableX) in exact r end).
Lemma e_baseX_ok N r : e_baseX N r=lin3xb7_level.baseX N r.
Proof. unfold e_baseX,lin3xb7_level.baseX. cbv zeta. eqv ltac:(rewrite ?e_rootsX_ok,?e_tableX_ok). Qed.
Definition e_crossLine (N:nat) (r:lin3w48_c_y01h_level.LineLevel) : bool := q_w48_c_y01g_num_twoT (lin3e221_loop.level N) (lin3w48_c_y01h_level.lQ r) &&& e_baseX N r.
Theorem e_crossLine_ok N r : e_crossLine N r=lin3xb7_level.crossLine N r.
Proof. unfold e_crossLine,lin3xb7_level.crossLine. rewrite q_w48_c_y01g_num_twoT_ok,e_baseX_ok. reflexivity. Qed.
(* level 117 *)
Definition e_shortBase := ltac:(let b:=eval cbv delta [lin3xd0_level.shortBase] in lin3xd0_level.shortBase in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0) in exact r end).
Lemma e_shortBase_ok N r rows : e_shortBase N r rows=lin3xd0_level.shortBase N r rows.
Proof. unfold e_shortBase,lin3xd0_level.shortBase. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok). Qed.
Definition e_shortLineF := ltac:(let b:=eval cbv delta [lin3xd0_level.shortLineF] in lin3xd0_level.shortLineF in let b:=eval pattern lin3w48_c_y01g_num.fullT,lin3xd0_level.shortBase,lin3w48_linefast.rowsF in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fullT e_shortBase lin3ya2_lin0.v_w48_linefast_rowsF) in exact r end).
Theorem e_shortLineF_ok N r : e_shortLineF N r=lin3xd0_level.shortLineF N r.
Proof. unfold e_shortLineF,lin3xd0_level.shortLineF. cbv zeta. eqv ltac:(rewrite ?q_w48_c_y01g_num_fullT_ok,?e_shortBase_ok,?lin3ya2_lin0.v_w48_linefast_rowsF_ok). Qed.
