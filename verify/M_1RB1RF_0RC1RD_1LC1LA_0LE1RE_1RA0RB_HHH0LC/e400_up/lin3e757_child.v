From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e626_kind lin3e630_seed lin3e640_stop lin3e739_finish lin3e739_lower lin3e739_pay lin3e757_bound lin3e757_scan lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e42_fast lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e41_tow lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e731_render.Aword lin3e731_render.Bword.
From L3 Require Import lin3e739_pay lin3e739_lower lin3e640_stop lin3e630_seed lin3e626_kind lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e727_object.scanning runsZ.
From L3 Require Import lin3e739_finish lin3e757_bound lin3e757_scan lin3e93_sweep.
Local Open Scope nat_scope.
Theorem paid_child e n d r h v p q w R c :
 let P:=dP d in let C:=Pnx P in
 RegA P -> 20<=p -> payBand p (S C) v -> fourFund d r h -> atTen d r h v w ->
 PEof C+10<=e -> looseRoom 15 C q -> cappedScan (p4 (e-6)) n 15 true C q (runsZ C (List.tl w) R) c ->
 exists dst,c -[tm]->* dst /\ measuredRear e n (PEof C) (q+C+3) (looseDigit d r h v) R dst.
Proof.
 intros P C G L B F (_ & _ & Eq & N & _) Scale Room Start.
 rewrite Eq in Start. exact (loose_cap e n C q _ R c Scale Room (paid_loose d r h v p G L B F N) Start).
Qed.
