From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3xs4_reg lin3xs4_over lin3xu1_four lin3xu1_fastgen lin3ex4_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast lin3xe2_reg lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xu1_prod (gen_reg.py): the regular product on stored tables, and its fast form; long table evaluations import this file and not the merge, so that a new branch does not make them stale *)
(* the regular product with FOUR's row parts, on stored tables *)
Definition prodAnyM (n0 z:nat) (t:anyLevel) : bool := match t with Reg r => lin3xu1_four.prodLevelM n0 z (lin3xs4_over.prodOf r) | Uni r => lin3xu1_four.prodLevelM n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem any_stepM n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodAnyM n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. intros Start Nx H. destruct t as [r|r|r];cbn [prodAnyM] in H;[|discriminate H|];exact (lin3xu1_four.prod_stepM n0 z _ src Start Nx H). Qed.
Lemma route_ofM n0 z t : lin3xu1_four.prodLevelM n0 z t=true -> level (S n0) mod 4<>0.
Proof.
 intros H E. unfold lin3xu1_four.prodLevelM in H. cbv zeta in H. apply both in H. destruct H as (_ & H). apply both in H. destruct H as (H & _).
 unfold lin3xs4_reg.oneStop,lin3xs4_reg.goneStop,lin3xs4_reg.twoStop,lin3xs4_reg.m2,lin3xs4_reg.m3,lin3ex4_pass.stopR in H. cbv zeta in H. rewrite E in H. cbn [Nat.eqb] in H. destruct (lin3xs4_reg.bandK (lin3xs4_reg.pS t));cbn in H;discriminate H.
Qed.
Lemma any_routeM n0 z t : prodAnyM n0 z t=true -> level (S n0) mod 4<>0.
Proof. intro H. destruct t as [r|r|r];cbn [prodAnyM] in H;[|discriminate H|];exact (route_ofM n0 z _ H). Qed.
Theorem keep_prodAny n0 z t : lin3xs4_over.prodAny n0 z t=true -> prodAnyM n0 z t=true.
Proof. intro H. destruct t as [r|r|r];cbn [lin3xs4_over.prodAny prodAnyM] in *;[|discriminate H|];exact (lin3xu1_four.keep_prod n0 z _ H). Qed.
Definition prodAnyMq (n0 z:nat) (t:anyLevel) : bool := match t with Reg r => lin3xu1_fastgen.q_xu1_four_prodLevelM n0 z (lin3xs4_over.prodOf r) | Uni r => lin3xu1_fastgen.q_xu1_four_prodLevelM n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Lemma prodAnyM_eq n0 z t : prodAnyMq n0 z t=prodAnyM n0 z t.
Proof. destruct t as [r|r|r];cbn [prodAnyMq prodAnyM];rewrite ?lin3xu1_fastgen.q_xu1_four_prodLevelM_ok;reflexivity. Qed.
Theorem prodAnyM_by n0 z t : prodAnyMq n0 z t=true -> prodAnyM n0 z t=true. Proof. rewrite prodAnyM_eq. exact (fun H=>H). Qed.
