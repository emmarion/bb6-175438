(* lin3ya3_fast, by hand (stage lin3ya3): fast form of the regular product lin3ya3_prod.prodT, equal to it for all arguments and widths. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xs4_over lin3xh0_reg.
From L3 Require Import lin3e221_loop lin3y03_num lin3xs4_reg lin3ya0_free lin3ya3_prod.
From L3 Require lin3ya3_z_xs4_fast lin3ya3_z_xu1_fastgen.
Local Open Scope nat_scope.
Section Any.
Context {w:Width}.
Definition oneQ : stopTest := orS oddS (orS lin3ya3_z_xs4_fast.q_xs4_reg_oneStop fullS).
Definition twoQ : stopTest := orS lin3ya3_z_xs4_fast.q_xs4_reg_twoStop fullL.
Definition prodQ (n0 z:nat) (t:ProdLevel) : bool := if numF (level (S n0)) z t then
 (let o:=oneQ n0 (pS t) (pQ t) in if (if o then true else twoQ n0 (pS t) (pQ t)) then lin3ya3_z_xu1_fastgen.q_xu1_four_partsM n0 z o t else false) else false.
Lemma oneQ_eq n0 s Q : oneQ n0 s Q=oneAll n0 s Q. Proof. unfold oneQ,oneAll,orS. rewrite lin3ya3_z_xs4_fast.q_xs4_reg_oneStop_ok. reflexivity. Qed.
Lemma twoQ_eq n0 s Q : twoQ n0 s Q=twoAll n0 s Q. Proof. unfold twoQ,twoAll,orS. rewrite lin3ya3_z_xs4_fast.q_xs4_reg_twoStop_ok. reflexivity. Qed.
Theorem prodQ_eq n0 z t : prodQ n0 z t=prodG oneAll twoAll n0 z t.
Proof. unfold prodQ,prodG. cbv zeta. rewrite oneQ_eq,twoQ_eq,lin3ya3_z_xu1_fastgen.q_xu1_four_partsM_ok. reflexivity. Qed.
Definition prodTq (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => prodQ n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => prodQ n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem prodT_eq n0 z t : prodTq n0 z t=prodT n0 z t.
Proof. destruct t as [r|r|r];cbn [prodTq];unfold prodT;cbn [prodAnyG];rewrite ?prodQ_eq;reflexivity. Qed.
Theorem prodT_by n0 z t : prodTq n0 z t=true -> prodT n0 z t=true. Proof. rewrite prodT_eq. exact (fun H=>H). Qed.
End Any.
