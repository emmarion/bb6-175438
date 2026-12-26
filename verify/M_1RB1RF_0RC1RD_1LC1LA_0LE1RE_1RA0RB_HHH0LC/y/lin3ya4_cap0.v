(* lin3ya4_cap0 (stage lin3ya4): rearCap n z : how much the rows from row two on may grow (the conclusion of lin3v22_cap.rear_grow, as a premise). *)
From L3 Require lin3v22_cap lin3e768_choose lin3e223_place lin3e41_tow lin3e671_law lin3e668_law lin3e653_start lin3f27_fold lin3f34_entry lin3e584_row lin3e221_loop lin3e699_guard lin3e35_kap lin3e257_measured.
From Coq Require Import Arith.
From L3 Require Import lin3e20_zone lin3e41_tow.
Local Open Scope nat_scope.
Definition rearCap n z : Prop := let k:=lin3e221_loop.level n in let q:=lin3e699_guard.lastTurn k in let C:=lin3e671_law.rootDate k in let P:=lin3e223_place.upperP k in let P2:=Pnx P in
 let m:=lin3e668_law.finalCall C in let x:=lin3e653_start.horizonX k in let T2:=S (m-x) in
 T2*(P2+3)+x/2+3*P2+10+lin3f27_fold.rowsGrow (lin3f34_entry.rearRows k z)<=(S (S q)-C)*(P+3)+8*lin3e41_tow.dP (lin3e584_row.profile k (S z)).
Theorem cap_old n z : lin3e221_loop.level n=z+7 -> lin3e768_choose.extra (lin3e221_loop.level n)=false -> rearCap n z.
Proof. exact (lin3v22_cap.rear_grow n z). Qed.
