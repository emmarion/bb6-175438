From L3 Require lin3e41_fin lin3e83_law lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_rows lin3i31_line lin3x17_row lin3x21_open lin3x34_c_x03_v_i31_cert.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
From L3 Require Import lin3i31_line.
Lemma root_window ka Q : (9<=ka<=166)%nat -> (Q<=432*4^(ka-6)+60)%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 pose proof (pow4_posZ (ka-6)) as T. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Theorem two_window ka j kc jc kk : (9<=ka<=166)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6)).
Proof.
 intros K J Cert. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6))).
 { apply (lin3x34_c_x03_v_i31_cert.two_rectJ ka j (432*4^(ka-6)+60) _ _ (72*4^(ka-6)-6+36*4^(ka-6)) K J Cert).
   - intros Q HQ. exact (root_window ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply coef_high. lia. }
 exact R.
Qed.
