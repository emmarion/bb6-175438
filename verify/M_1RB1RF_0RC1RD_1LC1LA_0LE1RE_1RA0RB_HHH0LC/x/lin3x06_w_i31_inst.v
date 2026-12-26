From L3 Require lin3e221_loop lin3i28_link lin3i31_cert lin3x03_v_i31_line.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3i28_link lin3i31_cert.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem rect_law n j kc jc kk : 9<=level n<=26 -> j<=38 -> certW (level n) j ->
 rectLaw n kc jc kk (72*4^(level n-6)-6) (36*4^(level n-6)).
Proof. intros K J Cert. exact (lin3x03_v_i31_line.two_window (level n) j kc jc kk K J Cert). Qed.
