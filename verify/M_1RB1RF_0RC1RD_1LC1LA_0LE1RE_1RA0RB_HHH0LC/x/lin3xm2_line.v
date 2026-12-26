From BusyCoq Require BB62 TM.
From L3 Require lin3ex6u_base lin3xe1_wire lin3xg2_branch lin3xg3_level lin3xg3_wide lin3xh4_wide lin3xi3_level lin3xj2_wide lin3xk4_wide lin3xk6_level lin3exe_occ lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3xh0_line.
Local Open Scope nat_scope.
(* lin3xm2_line: ONE checker for every line level, second merge.  N = INDEX = level - 4; the table type is lin3xh0_line.anyLine (Line / Occ), unchanged.
   On Line: rowOver (221: row two leaned) over priceOver (225: rows four and up by their price number, with the stops of lineDates, the merge root, the short merge, the lean CrossFour, the odd-turn collision)
   over leanOver (213) over collOver (209) over lin3xh0_line.lineAny.  The layers lineShort and lineSW are not repeated: lineAny holds them.  On Occ: allL2.
   Only a case split into the branches' own theorems; no new mathematics, no cap of its own. *)
Definition collOver (old:nat->lin3ex6u_base.LineLevel->bool) (N:nat) (r:lin3ex6u_base.LineLevel) : bool := if lin3xi3_level.collS N r then true else old N r.
Theorem collOver_level old : lin3xg2_branch.levelSound old -> lin3xg2_branch.levelSound (collOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold collOver in H. destruct (lin3xi3_level.collS N r) eqn:E;[exact (lin3xi3_level.line_collS N r src dst0 Start Run En E)|exact (Old N r src dst0 Start Run En H)].
Qed.
Theorem collOver_keep old N r : old N r=true -> collOver old N r=true.
Proof. intro H. unfold collOver. destruct (lin3xi3_level.collS N r);[reflexivity|exact H]. Qed.
Theorem lineAny_level : lin3xg2_branch.levelSound lineAny.
Proof. intros N r src dst0 Start Run En H. exact (all_levelL2 N (Line r) src dst0 Start Run En H). Qed.
Definition lineAll : nat->lin3ex6u_base.LineLevel->bool := lin3xk6_level.rowOver (lin3xk4_wide.priceOver (lin3xj2_wide.leanOver (collOver lineAny))).
Theorem lineAll_level : lin3xg2_branch.levelSound lineAll.
Proof. exact (lin3xk6_level.rowOver_level _ (lin3xk4_wide.priceOver_level _ (lin3xj2_wide.leanOver_level _ (collOver_level _ lineAny_level)))). Qed.
Definition allL3 (N:nat) (t:anyLine) : bool := match t with Line r => lineAll N r | Occ _ => allL2 N t end.
Theorem all_levelL3 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allL3 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof. intros Start Run En H. destruct t as [r|r];[exact (lineAll_level N r src dst0 Start Run En H)|exact (all_levelL2 N (Occ r) src dst0 Start Run En H)]. Qed.
(* KEEP: whatever an absorbed checker accepted is accepted *)
Theorem keep_rowL N r : lin3xk6_level.lineRowL N r=true -> allL3 N (Line r)=true.
Proof. exact (lin3xk6_level.rowOver_new _ N r). Qed.
Theorem keep_price N r : lin3xk4_wide.priceLine N r=true -> allL3 N (Line r)=true.
Proof. intro H. exact (lin3xk6_level.rowOver_keep _ N r (lin3xk4_wide.priceOver_new _ N r H)). Qed.
Theorem keep_lean N r : lin3xj2_wide.leanLine N r=true -> allL3 N (Line r)=true.
Proof. intro H. apply (lin3xk6_level.rowOver_keep _ N r),lin3xk4_wide.priceOver_keep. unfold lin3xj2_wide.leanOver. rewrite H. reflexivity. Qed.
Theorem keep_collS N r : lin3xi3_level.collS N r=true -> allL3 N (Line r)=true.
Proof. intro H. apply (lin3xk6_level.rowOver_keep _ N r),lin3xk4_wide.priceOver_keep,lin3xj2_wide.leanOver_keep. unfold collOver. rewrite H. reflexivity. Qed.
Theorem keep_allL2 N t : allL2 N t=true -> allL3 N t=true.
Proof. intro H. destruct t as [r|r];[|exact H]. apply (lin3xk6_level.rowOver_keep _ N r),lin3xk4_wide.priceOver_keep,lin3xj2_wide.leanOver_keep,collOver_keep. exact H. Qed.
Theorem keep_lineC N r : lin3xi3_level.lineC N r=true -> allL3 N (Line r)=true.
Proof. unfold lin3xi3_level.lineC. destruct (lin3xg3_wide.lineSW N r) eqn:E;[intros _;exact (keep_allL2 N _ (keep_lineSW N r E))|exact (keep_collS N r)]. Qed.
Theorem keep_lineLean N r : lin3xj2_wide.lineLean N r=true -> allL3 N (Line r)=true.
Proof. unfold lin3xj2_wide.lineLean,lin3xj2_wide.leanOver. destruct (lin3xj2_wide.leanLine N r) eqn:E;[intros _;exact (keep_lean N r E)|intro H;exact (keep_allL2 N _ (keep_lineShort N r H))]. Qed.
Theorem keep_lineRow N r : lin3xk6_level.lineRow N r=true -> allL3 N (Line r)=true.
Proof. unfold lin3xk6_level.lineRow,lin3xk6_level.rowOver. destruct (lin3xk6_level.lineRowL N r) eqn:E;[intros _;exact (keep_rowL N r E)|exact (keep_lineLean N r)]. Qed.
Theorem keep_linePrice N r : lin3xk4_wide.linePrice N r=true -> allL3 N (Line r)=true.
Proof.
 unfold lin3xk4_wide.linePrice,lin3xk4_wide.priceOver. destruct (lin3xk4_wide.priceLine N r) eqn:E;[intros _;exact (keep_price N r E)|]. unfold lin3xk4_wide.lineOld.
 destruct (lin3xj2_wide.lineLean N r) eqn:E1;[intros _;exact (keep_lineLean N r E1)|]. destruct (lin3xi3_level.lineC N r) eqn:E2;[intros _;exact (keep_lineC N r E2)|intro H;exact (keep_allL2 N (Line r) H)].
Qed.
