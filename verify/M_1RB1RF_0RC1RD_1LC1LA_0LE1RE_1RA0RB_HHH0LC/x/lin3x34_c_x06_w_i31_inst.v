From L3 Require lin3e221_loop lin3x21_open lin3x34_c_i28_link lin3x34_c_x03_v_i31_line.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem rect_law n j kc jc kk : 9<=level n<=166 -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (level n) j ->
 lin3x34_c_i28_link.rectLaw n kc jc kk (72*4^(level n-6)-6) (36*4^(level n-6)).
Proof. intros K J Cert. exact (lin3x34_c_x03_v_i31_line.two_window (level n) j kc jc kk K J Cert). Qed.
