From L3 Require lin3e221_loop lin3e226_space lin3e532_budget lin3ex6_open lin3ex6u_c_i28_link lin3ex6u_c_x03_v_i31_line lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3x03_pay lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget.
Import ListNotations.
From L3 Require Import lin3e226_space lin3h30_ladder lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Open Scope nat_scope.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem rect_law n j kc jc kk : 9<=level n<=level n -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (level n) j ->
 lin3ex6u_c_i28_link.rectLaw n kc jc kk (72*4^(level n-6)-6) (36*4^(level n-6)).
Proof. intros K J Cert. exact (lin3ex6u_c_x03_v_i31_line.two_window (level n) j kc jc kk K J Cert). Qed.
