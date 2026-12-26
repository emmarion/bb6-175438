From BusyCoq Require TM.
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e41_tow lin3e42_fast lin3e570_slots lin3e626_kind lin3e630_seed lin3e640_stop lin3e727_object lin3e739_loose lin3e739_lower lin3e739_pay lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e42_fast lin3e105_skel.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e731_render.Aword lin3e731_render.Bword.
From L3 Require Import lin3e739_pay lin3e227_upper lin3e739_lower lin3e739_loose lin3e640_stop lin3e630_seed lin3e570_slots lin3e626_kind.
Local Open Scope nat_scope.
Local Opaque scanning runsZ.
Definition looseDigit d r h v :=
 rN (Z.to_N (sentAt d r h (N.of_nat v)-tollL (Pnx (dP d)))).
Theorem finish_child n b d r h v p q w R c :
 let P:=dP d in let C:=Pnx P in
 RegA P -> 20<=p -> payBand p (S C) v -> fourFund d r h -> atTen d r h v w ->
 looseRoom b C q -> scanning n b true C q (runsZ C (List.tl w) R) c ->
 exists dst,c -[tm]->* dst /\ atRear n (b+1) (PEof C) (q+C+3) (looseDigit d r h v) R dst.
Proof.
 intros P C G L B F (_ & _ & Eq & N & _) Room Start.
 rewrite Eq in Start. exact (read_loose n b C q _ R c Room (paid_loose d r h v p G L B F N) Start).
Qed.
