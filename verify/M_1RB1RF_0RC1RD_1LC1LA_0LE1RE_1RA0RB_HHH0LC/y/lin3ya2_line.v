From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3y01g_cap lin3xf2_num lin3ex6u_fast lin3ex6u_base lin3xe5_num lin3xg2_dates lin3xg3_num lin3xf4_num lin3xf4_cap lin3xf3_level lin3xk6_num lin3xk6_cap lin3xk6_fast lin3xb7_cap lin3xb7_level lin3w48_linefast lin3w48_c_y01h_level lin3w48_c_y01g_fast.
From L3 Require lin3xg8_line lin3xg8_more lin3xh0_fastgen.
From L3 Require Import lin3ex6u_base lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base lin3xt5_line lin3ya2_line0.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3ya2_line: continues lin3ya2_line0: row two crossed (numsXF) and leaned (numsFN); these need lin3xh0_fastgen and lin3xk6_fast *)
Section Loops.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Local Notation T0 := (ltv ka X M).
Local Notation ent j := (getE ka X (table ka X (S (S M))) j).
Local Notation high0 := (lin3ya2_line0.high0 ka M X).
Local Notation zero0 := (lin3ya2_line0.zero0 ka M X).
Local Notation around_ok := (lin3ya2_line0.around_ok ka M X hx qx D).
Local Notation top_ok := (lin3ya2_line0.top_ok ka M X D).
Local Notation c1_ok := (lin3ya2_line0.c1_ok ka M c X hx D).
Local Notation c2_ok := (lin3ya2_line0.c2_ok ka M c X hx D).
Local Notation topL := (lin3ya2_line0.topL D).
Local Notation around := (lin3ya2_line0.around ka M X hx qx D).
Definition crossN (T:list lent) (u mu:Z) : bool :=
 at_ T 0 (fun l=>highLL pp l (u+1) ((u+1)/2)) &&& at_ T 0 (fun l=>highLL pp l (u+1) ((u+1)/2-2)) &&& lin3xh0_fastgen.q_xb7_cap_capGZ 3 ka 0 u (u/2) X &&&
 at_ T 0 (fun l=>zeroLL pp l mu) &&& at_ T 0 (fun l=>highLL pp l (mu+1) 0) &&& lin3xh0_fastgen.q_xb7_cap_capGZ 6 ka 0 (mu+1) 0 X.
Lemma cross_ok u mu : okL ka X=true -> crossN T0 u mu=true -> lin3xf3_level.crossT ka X u mu=true.
Proof.
 intros O H. unfold crossN in H. unfold lin3xf3_level.crossT. rewrite !lin3xh0_fastgen.q_xb7_cap_capGZ_ok in H. splits H.
 repeat match goal with E:at_ _ 0 (fun l=>highLL _ l _ _)=true |- _ => apply (high0 _ _ O) in E | E:at_ _ 0 (fun l=>zeroLL _ l _)=true |- _ => apply (zero0 _ O) in E end.
 repeat match goal with E:_=true |- _ => rewrite E;clear E end. reflexivity.
Qed.
Definition numsXL : bool := let T:=T0 in around T (topL T) (crossN T (9+4*hx+qx) m) (cuts2 pp c hx D T).
Lemma numsX_l : numsXL=true -> lin3xf3_level.numsXF ka M c X m hx qx D=true.
Proof. intro H. exact (around_ok _ _ _ _ _ _ H top_ok (cross_ok _ _) c2_ok). Qed.
(* row two leaned: lin3xk6_num.numsFN *)
Definition leanN (T:list lent) (u q mu:Z) : bool := lin3xk6_cap.bandZ ka 0 u (u/2) X &&& at_ T 0 (fun l=>zeroLL pp l mu) &&& (0<=?u) &&& (q=?0) &&& (u+1<?mu).
Lemma lean_ok u q mu : okL ka X=true -> leanN T0 u q mu=true -> lin3xk6_num.leanT2 ka X u q mu=true.
Proof.
 intros O H. unfold leanN in H. unfold lin3xk6_num.leanT2. splits H.
 repeat match goal with E:at_ _ 0 (fun l=>zeroLL _ l _)=true |- _ => apply (zero0 _ O) in E end. repeat match goal with E:_=true |- _ => rewrite E;clear E end. reflexivity.
Qed.
Definition numsNL : bool := let T:=T0 in around T (topL T) (leanN T (9+4*hx+qx) qx m) (cuts1 pp c hx D T).
Lemma numsN_l : numsNL=true -> lin3xk6_num.numsFN ka M c X m hx qx D=true.
Proof. intro H. exact (around_ok _ _ _ _ _ _ H top_ok (lean_ok _ _ _) c1_ok). Qed.
Definition numsXN : bool := if numsXL then true else lin3xh0_fastgen.q_xf3_level_numsXF ka M c X m hx qx D.
Theorem numsXN_ok : numsXN=lin3xf3_level.numsXF ka M c X m hx qx D. Proof. unfold numsXN. rewrite lin3xh0_fastgen.q_xf3_level_numsXF_ok. exact (keep _ _ numsX_l). Qed.
Definition numsNN : bool := if numsNL then true else lin3xk6_fast.numsRQ ka M c X m hx qx D.
Theorem numsNN_ok : numsNN=lin3xk6_num.numsFN ka M c X m hx qx D. Proof. unfold numsNN. rewrite lin3xk6_fast.numsRQ_ok. exact (keep _ _ numsN_l). Qed.
(* the same loops against the plain forms: names NAME_s *)
Theorem numsXN_s : numsXN=lin3xf3_level.numsX ka M c X m hx qx D. Proof. rewrite numsXN_ok. apply lin3xf3_level.nums_x. Qed.
Theorem numsNN_s : numsNN=lin3xk6_num.numsTN ka M c X m hx qx D. Proof. rewrite numsNN_ok. apply lin3xk6_num.nums_lN. Qed.
Theorem numsNN_q : numsNN=lin3xk6_fast.numsRQ ka M c X m hx qx D. Proof. rewrite numsNN_ok. symmetry. apply lin3xk6_fast.numsRQ_ok. Qed.
(* the line library below level 166 has its own copies of the same definitions *)
Theorem numsXN_f0 : numsXN=lin3xb7_level.numsXF ka M c X m hx qx D. Proof. rewrite numsXN_ok. reflexivity. Qed.
Theorem numsXN_0 : numsXN=lin3xb7_level.numsX ka M c X m hx qx D. Proof. rewrite numsXN_f0. apply lin3xb7_level.nums_x. Qed.
End Loops.
