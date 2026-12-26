From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3e221_loop lin3x32_frame lin3v05_end lin3i22_rear lin3ex6u_base lin3xh0_line lin3xm9_wide lin3xm9_fast lin3xs4_line lin3xu1_pass.
From L3 Require Import lin3xh0_line.
Local Open Scope nat_scope.
(* lin3xu1_line (gen_reg.py): SIXTH MERGE, line: allLM6 = lineLast lin3xm9_wide.allL4: the line product (any proved pass x any proved root and rows) after the widest checker refuses.  N = INDEX = level - 4; table type lin3xh0_line.anyLine, unchanged. *)
Definition lineSound (chk:nat->anyLine->bool) : Prop := forall N t (src dst0:Q*tape),c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> chk N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Definition lineAny (N:nat) (t:anyLine) : bool := match t with Line r => lin3xu1_pass.lineProdM N r | Occ _ => false end.
Theorem line_any_level : lineSound lineAny.
Proof. intros N t src dst0 Start Run En H. destruct t as [r|r];cbn [lineAny] in H;[exact (lin3xu1_pass.line_prod_M N r src dst0 Start Run En H)|discriminate H]. Qed.
Definition lineLast (old:nat->anyLine->bool) (N:nat) (t:anyLine) : bool := if old N t then true else lineAny N t.
Theorem line_last_level old : lineSound old -> lineSound (lineLast old).
Proof. intros Old N t src dst0 Start Run En H. unfold lineLast in H. destruct (old N t) eqn:E;[exact (Old N t src dst0 Start Run En E)|exact (line_any_level N t src dst0 Start Run En H)]. Qed.
Theorem line_last_keep old N t : old N t=true -> lineLast old N t=true.
Proof. intro H. unfold lineLast. rewrite H. reflexivity. Qed.
Theorem line_last_new old N t : lineAny N t=true -> lineLast old N t=true.
Proof. intro H. unfold lineLast. destruct (old N t);[reflexivity|exact H]. Qed.
Definition allLM6 : nat->anyLine->bool := lineLast lin3xm9_wide.allL4.
Theorem all_levelLM6 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allLM6 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof. exact (line_last_level _ lin3xm9_wide.all_levelL4 N t src dst0). Qed.
Theorem keep_allL4 N t : lin3xm9_wide.allL4 N t=true -> allLM6 N t=true.
Proof. exact (line_last_keep _ N t). Qed.
Theorem keep_lineProd N r : lin3xs4_line.lineProdT N r=true -> allLM6 N (Line r)=true.
Proof. intro H. exact (line_last_new _ N (Line r) (lin3xu1_pass.keep_lineT N r H)). Qed.
Theorem keep_lineM6 N r : lin3xu1_pass.lineProdM N r=true -> allLM6 N (Line r)=true.
Proof. exact (line_last_new _ N (Line r)). Qed.
(* the fast form *)
Definition lineAnyq (N:nat) (t:anyLine) : bool := match t with Line r => lin3xu1_pass.lineProdMF N r | Occ _ => false end.
Definition allLM6q (N:nat) (t:anyLine) : bool := if lin3xm9_fast.allL4q N t then true else lineAnyq N t.
Theorem allLM6_eq N t : allLM6q N t=allLM6 N t.
Proof. unfold allLM6q,allLM6,lineLast. rewrite lin3xm9_fast.allL4_eq. destruct t as [r|r];cbn [lineAnyq lineAny];rewrite ?lin3xu1_pass.line_prodM_eq;reflexivity. Qed.
Theorem allLM6_by N t : allLM6q N t=true -> allLM6 N t=true. Proof. rewrite allLM6_eq. exact (fun H=>H). Qed.
