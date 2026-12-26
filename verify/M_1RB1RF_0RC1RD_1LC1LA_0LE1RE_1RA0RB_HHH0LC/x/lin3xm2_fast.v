From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3ex6u_base lin3w48_fast lin3w48_c_y01g_num lin3xg8_reg lin3xg8_line lin3xh0_fast lin3xh0_fastgen lin3xi2_reg lin3xi3_level lin3xj2_fast lin3xj2_wide lin3xj5_fast lin3xj5_kid lin3xk0_kid lin3xk4_fast lin3xk4_wide lin3xk6_fast lin3xk6_level lin3xk6_num lin3xm2_fastgen.
From L3 Require Import lin3y01h_cap lin3e221_loop lin3xh0_reg lin3xh0_line lin3xm2_reg lin3xm2_line.
Local Open Scope nat_scope.
(* lin3xm2_fast: the fast forms of allR3 and allL3 (powers of lin3xg8), EQUAL to them for all arguments.  By hand on top of lin3xm2_fastgen (genfast.py) and the hand-written forms lin3xj2_fast, lin3xk4_fast, lin3xk6_fast. *)
Definition allCq (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if lin3xm2_fastgen.q_xk0_kid_kidL n0 z r then true else if lin3xj5_fast.q_xj5_kid_kidH n0 z r then true else lin3xh0_fast.allR2q n0 z t | _ => lin3xh0_fast.allR2q n0 z t end
 else lin3xh0_fast.allR2q n0 z t.
Theorem allC_eq n0 z t : allCq n0 z t=lin3xk0_kid.allC n0 z t.
Proof. unfold allCq,lin3xk0_kid.allC. destruct t as [r|r|r];rewrite ?lin3xm2_fastgen.q_xk0_kid_kidL_ok,?lin3xj5_fast.q_xj5_kid_kidH_ok,?lin3xh0_fast.allR2_eq;reflexivity. Qed.
Definition allR3q (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0 then allCq n0 z t
 else match t with Reg r => if lin3xm2_fastgen.q_xi2_reg_zeroLevelT n0 z r then true else allCq n0 z t | _ => allCq n0 z t end.
Theorem allR3_eq n0 z t : allR3q n0 z t=allR3 n0 z t.
Proof. unfold allR3q,allR3. destruct t as [r|r|r];rewrite ?lin3xm2_fastgen.q_xi2_reg_zeroLevelT_ok,?allC_eq;reflexivity. Qed.
Theorem allR3_by n0 z t : allR3q n0 z t=true -> allR3 n0 z t=true. Proof. rewrite allR3_eq. exact (fun H=>H). Qed.
(* 221's branch behind its own row two test (one power entry): a table whose row two is not leaned leaves the branch before the whole row table is evaluated *)
Definition leanGate (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 let X:=lin3w48_c_y01g_num.scaleZ (level N) in let q:=lin3ex6u_base.quo (lin3ex6u_base.lU r) in
 if (q=?0)%Z then lin3xk6_fast.leanE (lin3xg8_reg.q_w48_fast_direct (level N) X 0) X (9+4*lin3ex6u_base.idx (lin3ex6u_base.lU r)+q)%Z q (lin3ex6u_base.lM r) else false.
Lemma gate_ok N r : lin3xk6_level.lineRowL N r=true -> leanGate N r=true.
Proof.
 intro H. unfold lin3xk6_level.lineRowL in H. destruct (lin3ex6u_base.lR r);try discriminate H.
 unfold lin3xk6_level.baseTN,lin3xk6_level.tableTN,lin3xk6_num.rowsTN,lin3xk6_num.numsTN in H. rewrite !lazy_and in H.
 destruct H as (_ & (_ & (_ & ((_ & L) & _)))). unfold leanGate. cbv zeta. rewrite lin3xg8_reg.q_w48_fast_direct_ok,lin3xk6_fast.lean_l,L.
 unfold lin3xk6_num.leanT2 in L. rewrite !lazy_and in L. destruct L as ((_ & Q) & _). rewrite Q. reflexivity.
Qed.
Definition rowLq (N:nat) (r:lin3ex6u_base.LineLevel) : bool := if leanGate N r then lin3xk6_fast.lineRowLQ N r else false.
Theorem rowL_eq N r : rowLq N r=lin3xk6_level.lineRowL N r.
Proof.
 unfold rowLq. rewrite lin3xk6_fast.lineRowLQ_eq. destruct (leanGate N r) eqn:G;[reflexivity|].
 destruct (lin3xk6_level.lineRowL N r) eqn:E;[|reflexivity]. rewrite (gate_ok N r E) in G. discriminate G.
Qed.
Definition lineAllq (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if rowLq N r then true else if lin3xk4_fast.priceLineQ N r then true else if lin3xj2_fast.leanLineQ N r then true
 else if lin3xm2_fastgen.q_xi3_level_collSF N r then true else lin3xh0_fastgen.q_xh0_line_lineAny N r.
Theorem lineAll_eq N r : lineAllq N r=lineAll N r.
Proof.
 unfold lineAllq,lineAll,lin3xk6_level.rowOver,lin3xk4_wide.priceOver,lin3xj2_wide.leanOver,collOver.
 rewrite rowL_eq,lin3xk4_fast.priceLineQ_eq,lin3xj2_fast.leanLineQ_eq,lin3xm2_fastgen.q_xi3_level_collSF_ok,lin3xi3_level.collS_eq,lin3xh0_fastgen.q_xh0_line_lineAny_ok. reflexivity.
Qed.
Definition allL3q (N:nat) (t:anyLine) : bool := match t with Line r => lineAllq N r | Occ _ => lin3xh0_fast.allL2q N t end.
Theorem allL3_eq N t : allL3q N t=allL3 N t.
Proof. destruct t as [r|r];[exact (lineAll_eq N r)|exact (lin3xh0_fast.allL2_eq N (Occ r))]. Qed.
Theorem allL3_by N t : allL3q N t=true -> allL3 N t=true. Proof. rewrite allL3_eq. exact (fun H=>H). Qed.
